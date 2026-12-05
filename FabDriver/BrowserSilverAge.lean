module

public import FabDriver.BrowserConstructed

public section

namespace FabDriver

/-- Validate one Silver Age registered card-pool. -/
def browserSilverValidate := browserConstructedValidate 0

/-- Start a Silver Age duel from two registered card-pools. -/
def browserSilverStart := browserConstructedStart 0

/-- Apply an action from the requesting Silver Age seat's view. -/
def browserSilverMove := browserDuelMove

/-- Encode the board and legal actions visible to the requesting Silver Age seat. -/
def browserSilverView := browserDuelView

end FabDriver

end

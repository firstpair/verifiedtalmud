import VerifiedTalmud.Catalog
/-! 15a:12–13. The first clause troubles one view and the last clause troubles both. A true first flag selects the vote. The second marks the Sabbatical year as opposed to tithes. -/
namespace Talmud.EtrogPickingTime
open Catalog

def paragraph12 : List String := ["רישא", "קשיא", "לרב", "המנונא", "סיפא", "קשיא", "בין", "לרבה", "בין", "לרב", "המנונא"]
def paragraph13 : List String := ["תנאי", "היא", "דתניא", "אמר", "רבי", "יוסי", "אבטולמוס", "העיד", "משום", "חמשה", "זקנים", "אתרוג", "אחר", "לקיטתו", "למעשר", "ורבותינו", "נמנו", "באושא", "ואמרו", "אחר", "לקיטתו", "בין", "למעשר", "בין", "לשביעית"]

def words : List String := paragraph12 ++ paragraph13
abbrev byPicking (ushaVote sabbatical : Bool) := if ushaVote then true else !sabbatical

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 16).take 1 = ["יוסי"]) else
  false

theorem textualCase (first last : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 11 = ["רישא", "קשיא", "לרב", "המנונא", "סיפא", "קשיא", "בין", "לרבה", "בין", "לרב", "המנונא"]) ∧
    (first = 1 → last = 2 → first + last = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 23).take 3 = ["אחר", "לקיטתו", "למעשר"] ∧
     (words.drop 30).take 6 = ["אחר", "לקיטתו", "בין", "למעשר", "בין", "לשביעית"]) ∧
    (byPicking true s ≠ byPicking false s ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.EtrogPickingTime

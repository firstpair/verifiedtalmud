import VerifiedTalmud.Catalog
/-! 8a:6–7. For a personal vow and a designation of a particular animal the passage lists the same three kinds of loss. No change between those events can erase the difference in responsibility when the form of undertaking changes. Under Rabbi Shimon’s distinction there are three cases retaining responsibility, one for each kind of loss, and three without it. -/
namespace Talmud.ShimonAndTheThreeKindsOfLoss
open Catalog

def paragraph6 : List String := ["תנן", "התם", "אי", "זהו", "נדר", "האומר", "הרי", "עלי", "עולה", "איזו", "היא", "נדבה", "האומר", "הרי", "זו", "עולה", "ומה", "בין", "נדרים", "לנדבות", "נדרים", "מתו", "או", "נגנבו", "או", "אבדו", "חייב", "באחריותן", "נדבות", "מתו", "או", "נגנבו", "או", "אבדו", "אינו", "חייב", "באחריותן"]
def paragraph7 : List String := ["מנהני", "מילי", "דתנו", "רבנן", "(ויקרא", "א,", "ד)", "ונרצה", "לו", "לכפר", "עליו", "ר'", "שמעון", "אומר", "את", "שעליו", "חייב", "באחריותו", "ואת", "שאינו", "עליו", "אינו", "חייב", "באחריותו"]

def words : List String := paragraph6 ++ paragraph7
inductive Loss where
 | died | stolen | lost
 deriving DecidableEq
def responsible (personal : Bool) (_event : Loss) := personal

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 49).take 1 = ["שמעון"]) else
  false

theorem textualCase (a b : Bool) (x y : Loss) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 6).take 3 = ["הרי", "עלי", "עולה"] ∧
     (words.drop 13).take 3 = ["הרי", "זו", "עולה"] ∧
     (words.drop 20).take 8 = ["נדרים", "מתו", "או", "נגנבו", "או", "אבדו", "חייב", "באחריותן"] ∧
     (words.drop 28).take 9 = ["נדבות", "מתו", "או", "נגנבו", "או", "אבדו", "אינו", "חייב", "באחריותן"]) ∧
    (responsible a x = responsible b y ↔ a = b) := by
  refine ⟨by decide, ?_⟩
  simp [responsible]

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 51).take 4 = ["את", "שעליו", "חייב", "באחריותו"] ∧
     (words.drop 55).take 6 = ["ואת", "שאינו", "עליו", "אינו", "חייב", "באחריותו"]) ∧
    (let events := [Loss.died,Loss.stolen,Loss.lost]
    (events.filter (responsible true)).length = 3 ∧ (events.filter (responsible false)).length = 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShimonAndTheThreeKindsOfLoss

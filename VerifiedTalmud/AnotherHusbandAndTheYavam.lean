import VerifiedTalmud.Catalog
/-! 81a:9. Isolate the condition in the written marriage contract. Rav Ashi’s inclusion matters precisely when the levirate route is available and an unrelated marriage is not. In the levirate case also test Beit Shammai’s premise that a collectible document is treated as collected. The model needs both interpretive steps. -/
namespace Talmud.AnotherHusbandAndTheYavam
open Catalog

def words : List String := ["והא", "בעינן", "כשתנשאי", "לאחר", "תטלי", "מה", "שכתוב", "ליכי", "וליכא"]
def context81ap10 : List String := ["אמר", "רב", "אשי", "יבם", "נמי", "כאחר", "דמי:"]
def context81ap8 : List String := ["קסברי", "בית", "שמאי", "שטר", "העומד", "לגבות", "כגבוי", "דמי"]


def another (unrelated levir includeLevir : Bool) :=
  unrelated || (levir && includeLevir)
def deemed (collectible readyCounts : Bool) := collectible && readyCounts

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((context81ap10.drop 0).take 3 = ["אמר", "רב", "אשי"]) else
  false

theorem interpretation (u l : Bool) :
    (inPassage «rav-ashi» = true ∧
     (context81ap10.drop 3).take 4 = ["יבם", "נמי", "כאחר", "דמי:"] ∧
     (words.drop 0).take 4 = ["והא", "בעינן", "כשתנשאי", "לאחר"] ∧
     (words.drop 8).take 1 = ["וליכא"]) ∧
    (another u l true ≠ another u l false ↔ u = false ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases l <;> decide

theorem secondStep (a b : Bool) :
    (inPassage «rav-ashi» = true ∧
     (context81ap8.drop 3).take 5 = ["שטר", "העומד", "לגבות", "כגבוי", "דמי"] ∧
     (words.drop 4).take 4 = ["תטלי", "מה", "שכתוב", "ליכי"]) ∧
    (deemed (another false true a) b = true ↔ a = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AnotherHusbandAndTheYavam

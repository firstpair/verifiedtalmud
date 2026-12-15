import VerifiedTalmud.Catalog
/-! 121a:6. The first flag marks a Jewish child, the second one acting at his father’s wish. Rabbi Yoḥanan limits the mishna to a child acting for his father. The first flag marks a gentile, the second one acting for a Jew. A gentile acts on his own accord. -/
namespace Talmud.ChildExtinguishingForHisFather
open Catalog

def words : List String := ["אבל", "קטן", "שבא", "לכבות", "אין", "שומעין", "לו", "מפני", "ששביתתו", "עליהן:", "שמעת", "מינה", "קטן", "אוכל", "נבלות", "ב\"ד", "מצווין", "עליו", "להפרישו", "אמר", "רבי", "יוחנן", "בקטן", "העושה", "לדעת", "אביו", "דכוותה", "גבי", "נכרי", "דקא", "עביד", "לדעתיה", "דישראל", "מי", "שרי", "נכרי", "לדעתיה", "דנפשיה", "עביד:"]

abbrev mustStop (jewishChild forFather : Bool) : Bool := jewishChild && forFather
abbrev ownAccord (gentile forJew : Bool) : Bool := gentile || !forJew

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 21).take 1 = ["יוחנן"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 22).take 4 = ["בקטן", "העושה", "לדעת", "אביו"]) ∧
    (mustStop true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (j : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 35).take 4 = ["נכרי", "לדעתיה", "דנפשיה", "עביד:"]) ∧
    (ownAccord true j = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

end Talmud.ChildExtinguishingForHisFather

import VerifiedTalmud.Catalog
/-! 144b:5–6. The flags mark that we follow Rabbi Eliezer and that somewhere, as in Arabia, people keep such thorns. Then the thorns render the vineyard forbidden. Rabbi Eliezer is written ר״א here and is not named. The flags mark that the custom belongs to a whole place and that it belongs to one individual. A custom of a whole place counts; an individual’s view is set aside. -/
namespace Talmud.ThornsKeptInArabia
open Catalog

def paragraph5 : List String := ["אין", "דתנן", "המקיים", "קוצים", "בכרם", "ר\"א", "אומר", "קדש", "וחכ\"א", "אינו", "מקדש", "אלא", "דבר", "שכמוהו", "מקיימין", "וא\"ר", "חנינא", "מ\"ט", "דרבי", "אליעזר", "שכן", "בערביא", "מקיימין", "קוצי", "שדות", "לגמליהם"]
def paragraph6 : List String := ["מידי", "איריא", "דערביא", "אתרא", "הכא", "בטלה", "דעתו", "אצל", "כל", "אדם"]

def words : List String := paragraph5 ++ paragraph6
abbrev thornsSanctify (eliezerView keptSomewhere : Bool) : Bool := eliezerView && keptSomewhere
abbrev customCounts (wholePlace individual : Bool) : Bool := wholePlace && !individual

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 16).take 1 = ["חנינא"]) else
  false

theorem textualCase (e k : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 20).take 6 = ["שכן", "בערביא", "מקיימין", "קוצי", "שדות", "לגמליהם"]) ∧
    (thornsSanctify e k = true ↔ e = true ∧ k = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases k <;> decide

theorem consequence (w i : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 31).take 5 = ["בטלה", "דעתו", "אצל", "כל", "אדם"]) ∧
    (customCounts w i = true ↔ w = true ∧ i = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases i <;> decide

end Talmud.ThornsKeptInArabia

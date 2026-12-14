import VerifiedTalmud.Catalog
/-! 42a:5. The flags record that the victim is a large animal and that the attacker is a lion. A wolf’s attack counts only for a small animal; a lion’s counts for a large one too. The flags record that the animal was injured and that an animal with such an injury can live. -/
namespace Talmud.WolfForTheSmallLionForTheLarge
open Catalog

def words : List String := ["נפלה", "מן", "הגג", "נשתברו", "רוב", "צלעותיה", "ודרוסת", "הזאב", "רבי", "יהודה", "אומר", "דרוסת", "הזאב", "בדקה", "ודרוסת", "ארי", "בגסה", "דרוסת", "הנץ", "בעוף", "הדק", "ודרוסת", "הגס", "בעוף", "הגס", "זה", "הכלל", "כל", "שאין", "כמוה", "חיה", "טרפה:"]

abbrev attackTereifa (largeVictim lionAttacker : Bool) := !largeVictim || lionAttacker
abbrev tereifaRule (injured canLive : Bool) := injured && !canLive

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 8).take 4 = ["רבי", "יהודה", "אומר", "דרוסת"]) else
  false

theorem textualCase (l a : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 11).take 6 = ["דרוסת", "הזאב", "בדקה", "ודרוסת", "ארי", "בגסה"]) ∧
    (attackTereifa l a = false ↔ l = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases a <;> decide

theorem consequence (i c : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 25).take 6 = ["זה", "הכלל", "כל", "שאין", "כמוה", "חיה"]) ∧
    (tereifaRule i c = true ↔ i = true ∧ c = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases c <;> decide

end Talmud.WolfForTheSmallLionForTheLarge

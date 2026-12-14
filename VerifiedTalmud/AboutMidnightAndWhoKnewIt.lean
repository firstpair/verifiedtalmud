import VerifiedTalmud.Catalog
/-! 3b:27–28. The number 0 stands for “at midnight” (baḥatzot) and 1 for “about midnight” (kaḥatzot). God said “at midnight”; Moses, who did not know the exact moment, said “about midnight”. The Gemara concludes that Moses was in doubt but David knew the exact time of midnight, so for him the precise word applies. -/
namespace Talmud.AboutMidnightAndWhoKnewIt
open Catalog

def paragraph27 : List String := ["ודוד", "מי", "הוה", "ידע", "פלגא", "דליליא", "אימת", "השתא", "משה", "רבינו", "לא", "הוה", "ידע", "דכתיב", "(שמות", "יא)", "כחצות", "הלילה", "אני", "יוצא", "בתוך", "מצרים"]
def paragraph28 : List String := ["מאי", "כחצות", "אילימא", "דאמר", "ליה", "קודשא", "בריך", "הוא", "כחצות", "מי", "איכא", "ספיקא", "קמי", "שמיא", "אלא", "דאמר", "ליה", "(למחר)", "בחצות", "(כי", "השתא)", "ואתא", "איהו", "ואמר", "כחצות", "אלמא", "מספקא", "ליה", "ודוד", "הוה", "ידע"]

def words : List String := paragraph27 ++ paragraph28
abbrev knewMidnight (p : Person) : Bool := decide (p ≠ «moses»)
abbrev wordUsed (speakerKnows : Bool) : Nat := if speakerKnows then 0 else 1

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 7).take 3 = ["השתא", "משה", "רבינו"]) else
  if p = «king-david» then decide ((words.drop 50).take 3 = ["ודוד", "הוה", "ידע"]) else
  false

theorem textualCase  :
    (inPassage «moses» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 7).take 6 = ["השתא", "משה", "רבינו", "לא", "הוה", "ידע"]) ∧
    (wordUsed (knewMidnight «moses») = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «moses» = true ∧
     inPassage «king-david» = true ∧
     (words.drop 50).take 3 = ["ודוד", "הוה", "ידע"]) ∧
    (wordUsed (knewMidnight «king-david») = 0 ∧ knewMidnight «king-david» ≠ knewMidnight «moses») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AboutMidnightAndWhoKnewIt

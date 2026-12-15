import VerifiedTalmud.Catalog
/-! 73a:7–8. The first flag says permitted liquid fell into forbidden, the second that the reading follows Rav Dimi. For him every clause speaks of the permitted falling into the forbidden. The first flag says it is poured from a small canteen, the second that it is being poured. From a small canteen, whose stream is thin, each first drop is nullified; from a barrel it is not. Rav Yitzḥak bar Yosef reports this from Rabbi Yoḥanan. -/
namespace Talmud.RavDimiAndTheSmallCanteen
open Catalog

def paragraph7 : List String := ["ומדרישא", "במיא", "דאיסורא", "סיפא", "נמי", "במיא", "דאיסורא", "וקתני", "סיפא", "מים", "ביין", "בנותן", "טעם", "אמר", "לך", "רב", "דימי", "כולה", "מתני'", "התירא", "לגו", "איסורא", "ורישא", "דקא", "נפיל", "חמרא", "דהתירא", "למיא", "דאיסורא", "סיפא", "דקא", "נפיל", "מיא", "דהתירא", "לחמרא", "דאיסורא"]
def paragraph8 : List String := ["כי", "אתא", "רב", "יצחק", "בר", "יוסף", "א\"ר", "יוחנן", "המערה", "יין", "נסך", "מצרצור", "קטן", "לבור", "אפילו", "כל", "היום", "כולו", "ראשון", "ראשון", "בטל", "ודוקא", "צרצור", "קטן", "דלא", "נפיש", "עמודיה", "אבל", "חבית", "דנפיש", "עמודיה", "לא"]

def words : List String := paragraph7 ++ paragraph8
abbrev mishnaCase (permittedFallsIn followsDimi : Bool) : Bool := !followsDimi || permittedFallsIn
abbrev firstFirstNullified (smallCanteen pouring : Bool) : Bool := smallCanteen && pouring

def inPassage (p : Person) : Bool :=
  if p = «rav-dimi» then decide ((words.drop 15).take 2 = ["רב", "דימי"]) else
  if p = «rav-yitzhak-b-yosef» then decide ((words.drop 38).take 4 = ["רב", "יצחק", "בר", "יוסף"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rav-dimi» = true ∧
     inPassage «rav-yitzhak-b-yosef» = true ∧
     (words.drop 19).take 3 = ["התירא", "לגו", "איסורא"]) ∧
    (mishnaCase p true = p ∧ mishnaCase p false = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-dimi» = true ∧
     inPassage «rav-yitzhak-b-yosef» = true ∧
     (words.drop 54).take 3 = ["ראשון", "ראשון", "בטל"]) ∧
    (firstFirstNullified s true = s ∧ firstFirstNullified s false = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.RavDimiAndTheSmallCanteen

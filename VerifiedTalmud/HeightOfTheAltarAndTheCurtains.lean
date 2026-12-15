import VerifiedTalmud.Catalog
/-! 59b:9–10. Heights are in cubits. Rabbi Yehuda notes that the courtyard curtains were only five cubits high, so a priest atop a ten-cubit altar would be visible from outside. His own figure of three cubits is from the baraita’s earlier lines and is assumed here. The Tabernacle was ten cubits high and the verse juxtaposes it with the altar, so the altar was also ten. -/
namespace Talmud.HeightOfTheAltarAndTheCurtains
open Catalog

def paragraph9 : List String := ["אמר", "ליה", "רבי", "יהודה", "(והלא", "כבר", "נאמר", "ואת", "החצר", "מאה", "אמה", "וקומה", "חמש", "אמות", "וגו')", "אפשר", "כהן", "עומד", "ע\"ג", "המזבח", "ועבודה", "בידו", "וכל", "העם", "רואין", "אותו", "מבחוץ"]
def paragraph10 : List String := ["אמר", "לו", "ר'", "יוסי", "והלא", "כבר", "נאמר", "(במדבר", "ד,", "כו)", "ואת", "קלעי", "החצר", "ואת", "מסך", "שער", "החצר", "אשר", "על", "המשכן", "ועל", "המזבח", "מה", "משכן", "י'", "אמות", "אף", "מזבח", "י'", "אמות", "ואומר", "(שמות", "לח,", "יב)", "קלעים", "חמש", "עשרה"]

def words : List String := paragraph9 ++ paragraph10
abbrev courtHeight : Nat := 5
abbrev altarHeight (yose : Bool) : Nat := if yose then 10 else 3

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 2 = ["רבי", "יהודה"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 29).take 2 = ["ר'", "יוסי"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 15).take 5 = ["אפשר", "כהן", "עומד", "ע\"ג", "המזבח"]) ∧
    (courtHeight < altarHeight true ∧ altarHeight false < courtHeight) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 49).take 8 = ["מה", "משכן", "י'", "אמות", "אף", "מזבח", "י'", "אמות"]) ∧
    (altarHeight true = 10) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HeightOfTheAltarAndTheCurtains

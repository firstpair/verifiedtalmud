import VerifiedTalmud.Catalog
/-! 32b:6–8. Each immersion needs two sanctifications of hands and feet. For the five immersions of the day, a figure from the earlier mishna, that is ten. The first flag marks a holy place and the second treating immersion like sanctification. Since the verse uses immersion like sanctification, immersion too is in a holy place. Rabbi Yehuda derives sanctification from Rabbi Elazar son of Rabbi Shimon in ¶8. -/
namespace Talmud.ImmersionLikeSanctification
open Catalog

def paragraph6 : List String := ["ומנין", "שכל", "טבילה", "וטבילה", "צריכה", "ב'", "קידושין", "תלמוד", "לומר", "ופשט", "ורחץ", "ורחץ", "ולבש", "האי", "בטבילה", "כתיב", "אם", "אינו", "ענין", "לטבילה", "דנפקא", "ליה", "מבגדי", "קדש", "הם", "תנהו", "ענין", "לקידוש"]
def paragraph7 : List String := ["וליכתביה", "רחמנא", "בלשון", "קידוש", "הא", "קמ\"ל", "דטבילה", "כקידוש", "מה", "קידוש", "במקום", "קדוש", "אף", "טבילה", "במקום", "קדוש"]
def paragraph8 : List String := ["ורבי", "יהודה", "קידוש", "מנא", "ליה", "נפקא", "ליה", "מדרבי", "אלעזר", "בר'", "שמעון"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
abbrev sanctifications (immersions : Nat) : Nat := 2 * immersions
abbrev validImmersion (inHolyPlace likeSanctification : Bool) := inHolyPlace || !likeSanctification

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 44).take 2 = ["ורבי", "יהודה"]) else
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 51).take 4 = ["מדרבי", "אלעזר", "בר'", "שמעון"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 0).take 7 = ["ומנין", "שכל", "טבילה", "וטבילה", "צריכה", "ב'", "קידושין"]) ∧
    (sanctifications 5 = 10 ∧ sanctifications (n + 1) = sanctifications n + 2) := by
  refine ⟨by decide, ?_⟩
  unfold sanctifications
  omega

theorem consequence (l : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 36).take 8 = ["מה", "קידוש", "במקום", "קדוש", "אף", "טבילה", "במקום", "קדוש"]) ∧
    (validImmersion false true = false ∧ validImmersion true l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.ImmersionLikeSanctification

import VerifiedTalmud.Catalog
/-! 60b:8–9. A Paschal lamb slaughtered for those who can eat it and for those who cannot is valid, but one slaughtered for non-eaters alone is disqualified. The first flag is that the slaughterer named eaters; the second that he named non-eaters. Rav Adda bar Ahava is left unnamed: the catalog has two entries for him that cannot yet be told apart. Rava answers that, when nothing is said, a Paschal lamb stands to be slaughtered for its eaters; so an unstated purpose counts as slaughter for eaters, whether or not eaters are named. -/
namespace Talmud.EatersAndNonEatersOfThePaschalLamb
open Catalog

def paragraph8 : List String := ["א\"ל", "רב", "אדא", "בר", "אהבה", "לרבא", "דילמא", "שאני", "היכא", "דאמר", "מהיכא", "דלא", "אמר", "דהא", "לאוכליו", "ושלא", "לאוכליו", "כשר", "וכל", "היכא", "דשחיט", "ליה", "שלא", "לאוכליו", "לחודיה", "פסול", "ואמאי", "הא", "סתמא", "לאוכליו", "קאי", "אלא", "שאני", "היכא", "דאמר", "מהיכא", "דלא", "אמר", "הכי", "נמי", "שאני", "היכא", "דאמר", "מהיכא", "דלא", "אמר"]
def paragraph9 : List String := ["א\"ל", "מידי", "איריא", "בשלמא", "התם", "כמה", "דלא", "עקר", "ליה", "בשחיטה", "סתמיה", "ודאי", "לשמו", "קאי", "אלא", "הכא", "סתמיה", "לאוכליו", "קאי"]

def words : List String := paragraph8 ++ paragraph9
abbrev validFor (namedEaters namedNonEaters : Bool) := namedEaters || !namedNonEaters

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 5).take 1 = ["לרבא"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 14).take 4 = ["לאוכליו", "ושלא", "לאוכליו", "כשר"]) ∧
    (validFor true n = true ∧ validFor false n = !n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (e : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 60).take 5 = ["אלא", "הכא", "סתמיה", "לאוכליו", "קאי"]) ∧
    (validFor e false = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.EatersAndNonEatersOfThePaschalLamb

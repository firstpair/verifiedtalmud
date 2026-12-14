import VerifiedTalmud.Catalog
/-! 18a:10–11. The first flag says one recounts God’s praise; the second that he does so to excess. Rabbi Yoḥanan’s name is abbreviated after the abbreviation for said. A word is worth a sela and silence two. The comparison counts a single word against a single silence. Rabbi Yehuda of Kefar Gibboraya, who teaches the verse, is not in the catalog. -/
namespace Talmud.SilenceIsWorthTwo
open Catalog

def paragraph10 : List String := ["אמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "המספר", "בשבחו", "של", "הקב\"ה", "יותר", "מדאי", "נעקר", "מן", "העולם", "שנאמר", "(איוב", "לז,", "כ)", "היסופר", "לו", "כי", "אדבר", "אם", "אמר", "איש", "כי", "יבלע"]
def paragraph11 : List String := ["דרש", "ר'", "יהודה", "איש", "כפר", "גבוריא", "ואמרי", "לה", "איש", "כפר", "גבור", "חיל", "מאי", "דכתיב", "(תהלים", "סה,", "ב)", "לך", "דומיה", "תהלה", "סמא", "דכולה", "משתוקא", "כי", "אתא", "רב", "דימי", "אמר", "אמרי", "במערבא", "מלה", "בסלע", "משתוקא", "בתרין:"]

def words : List String := paragraph10 ++ paragraph11
abbrev uprooted (praisesGod excessively : Bool) := praisesGod && excessively
abbrev value (words silences : Nat) : Nat := words + 2 * silences

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 0).take 5 = ["אמר", "רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 2 = ["יוחנן", "המספר"]) else
  if p = «rav-dimi» then decide ((words.drop 53).take 3 = ["אתא", "רב", "דימי"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-dimi» = true ∧
     (words.drop 11).take 5 = ["יותר", "מדאי", "נעקר", "מן", "העולם"]) ∧
    (uprooted true e = e ∧ uprooted false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (w s : Nat) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-dimi» = true ∧
     (words.drop 57).take 6 = ["אמרי", "במערבא", "מלה", "בסלע", "משתוקא", "בתרין:"]) ∧
    (w = 1 → s = 0 → value w s = 1 ∧ value s w = 2) := by
  refine ⟨by decide, ?_⟩
  unfold value
  omega

end Talmud.SilenceIsWorthTwo

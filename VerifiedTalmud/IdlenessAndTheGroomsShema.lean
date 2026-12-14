import VerifiedTalmud.Catalog
/-! 55a:3–4. The flags mark what others do and what he does. Abstaining from labor while everyone works looks presumptuous; reciting Shema with everyone does not. Rabbi Yoḥanan instead reverses the attributions. The groom’s Shema requires concentration he plainly lacks, so reciting it looks presumptuous. The flags mark a requirement of intent and his ability to concentrate. Rabban Shimon ben Gamliel, the Tanna of both mishnayot, is taken as Rabban Shimon ben Gamliel II. -/
namespace Talmud.IdlenessAndTheGroomsShema
open Catalog

def paragraph3 : List String := ["אמר", "ר'", "יוחנן", "מוחלפת", "השיטה", "רב", "שישא", "בריה", "דרב", "אידי", "אמר", "לא", "תיפוך", "דרבנן", "אדרבנן", "לא", "קשיא", "הכא", "כיון", "דכולי", "עלמא", "עבדי", "מלאכה", "ואיהו", "לא", "עביד", "מיחזי", "כיוהרא", "אבל", "התם", "כיון", "דכולי", "עלמא", "קרי", "ואיהו", "נמי", "קרי", "לא", "מיחזי", "כיוהרא"]
def paragraph4 : List String := ["דר'", "שמעון", "בן", "גמליאל", "אדרשב\"ג", "לא", "קשיא", "התם", "הוא", "דבעינן", "כוונה", "ואנן", "סהדי", "דלא", "מצי", "כווני", "דעתיה", "מיחזי", "כיוהרא", "אבל", "הכא", "לא", "מיחזי", "כיוהרא", "אמרי", "מלאכה", "היא", "דלית", "ליה", "פוק", "חזי", "כמה", "בטלני", "איכא", "בשוקא:"]

def words : List String := paragraph3 ++ paragraph4
abbrev looksArrogant (othersAct heActs : Bool) := othersAct != heActs
abbrev shemaArrogant (needsIntent canConcentrate : Bool) := needsIntent && !canConcentrate

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 3 = ["אמר", "ר'", "יוחנן"]) else
  if p = «rav-shesha-b-rav-idi» then decide ((words.drop 5).take 5 = ["רב", "שישא", "בריה", "דרב", "אידי"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 40).take 4 = ["דר'", "שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase (o h : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-shesha-b-rav-idi» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 19).take 7 = ["דכולי", "עלמא", "עבדי", "מלאכה", "ואיהו", "לא", "עביד"]) ∧
    (looksArrogant true h = !h ∧ looksArrogant o o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases h <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-shesha-b-rav-idi» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 49).take 4 = ["דבעינן", "כוונה", "ואנן", "סהדי"]) ∧
    (shemaArrogant true c = !c ∧ shemaArrogant false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.IdlenessAndTheGroomsShema

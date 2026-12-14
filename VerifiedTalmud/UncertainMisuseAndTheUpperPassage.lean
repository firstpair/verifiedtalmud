import VerifiedTalmud.Catalog
/-! 22b:1–3. The first flag marks Rabbi Akiva’s view, the second an uncertain misuse. Rabbi Akiva obligates; the Rabbis exempt. The first flag marks Rav Pappa’s account, the second Rabbi Akiva’s. Rav Pappa says all agree that the earlier passage is learned from the later one; otherwise there is no source for slaughtering a young bull in the north. -/
namespace Talmud.UncertainMisuseAndTheUpperPassage
open Catalog

def paragraph1 : List String := ["גמ׳", "ת\"ר", "(ויקרא", "ה,", "יז)", "ואם", "נפש", "לחייב", "על", "ספק", "מעילות", "אשם", "תלוי", "דברי", "ר'", "עקיבא", "וחכמים", "פוטרים"]
def paragraph2 : List String := ["לימא", "בהא", "קא", "מיפלגי", "דר'", "עקיבא", "סבר", "למדין", "עליון", "מתחתון", "ורבנן", "סברי", "אין", "למדין", "עליון", "מתחתון"]
def paragraph3 : List String := ["אמר", "רב", "פפא", "דכולי", "עלמא", "למדין", "עליון", "מתחתון", "דאם", "כן", "צפון", "בבן", "בקר", "לא", "משכחת", "להו"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev provisionalGuilt (akivaView uncertainMisuse : Bool) := akivaView && uncertainMisuse
abbrev learnsUpperFromLower (pappaView akivaView : Bool) := pappaView || akivaView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 13).take 4 = ["דברי", "ר'", "עקיבא", "וחכמים"]) else
  if p = «rav-pappa» then decide ((words.drop 34).take 3 = ["אמר", "רב", "פפא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 7).take 6 = ["לחייב", "על", "ספק", "מעילות", "אשם", "תלוי"]) ∧
    (provisionalGuilt a true = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rav-pappa» = true ∧
     (words.drop 37).take 5 = ["דכולי", "עלמא", "למדין", "עליון", "מתחתון"]) ∧
    (learnsUpperFromLower true false = true ∧ learnsUpperFromLower false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UncertainMisuseAndTheUpperPassage

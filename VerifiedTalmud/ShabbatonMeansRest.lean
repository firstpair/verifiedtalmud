import VerifiedTalmud.Catalog
/-! 32a:7–8. The first flag says the verse says “remembrance”, the second that it says “blast”; these give remembrances and shofarot. The first speaker, ר"א, is left unnamed. The flag says the verse opens with shabbaton. Rabbi Akiva reads it as sanctifying the day by refraining from labor, since the verse opens with it. -/
namespace Talmud.ShabbatonMeansRest
open Catalog

def paragraph7 : List String := ["ומנין", "שאומרים", "מלכיות", "זכרונות", "ושופרות", "ר\"א", "אומר", "דכתיב", "(ויקרא", "כג,", "כד)", "שבתון", "זכרון", "תרועה", "מקרא", "קדש", "שבתון", "זה", "קדושת", "היום", "זכרון", "אלו", "זכרונות", "תרועה", "אלו", "שופרות", "מקרא", "קדש", "קדשהו", "בעשיית", "מלאכה"]
def paragraph8 : List String := ["אמר", "לו", "רבי", "עקיבא", "מפני", "מה", "לא", "נאמר", "שבתון", "שבות", "שבו", "פתח", "הכתוב", "תחילה", "אלא", "שבתון", "קדשהו", "בעשיית", "מלאכה", "זכרון", "אלו", "זכרונות", "תרועה", "אלו", "שופרות", "מקרא", "קדש", "זו", "קדושת", "היום"]

def words : List String := paragraph7 ++ paragraph8
abbrev versesSupply (zikaron terua : Bool) : Bool := zikaron && terua
abbrev readsAsRest (p : Person) (opensWithShabbaton : Bool) : Bool := decide (p = «rabbi-akiva») && opensWithShabbaton

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 33).take 2 = ["רבי", "עקיבא"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 20).take 6 = ["זכרון", "אלו", "זכרונות", "תרועה", "אלו", "שופרות"]) ∧
    (versesSupply a b = true ↔ (a = true ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (words.drop 31).take 9 = ["אמר", "לו", "רבי", "עקיבא", "מפני", "מה", "לא", "נאמר", "שבתון"]) ∧
    (readsAsRest «rabbi-akiva» b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.ShabbatonMeansRest

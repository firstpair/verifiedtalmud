import VerifiedTalmud.Catalog
/-! 33b:12–13. If the honour of those who learn it is enough to require standing, the Torah itself, whose honour is no less, requires it all the more. He told Rabbi Ya’akov bar Zavdi and his companion that they are sages and he an associate, and that the Torah does not rise for its learners. Only with neither reason would they have to rise. Rabbi Elai, the companion, is left unnamed. -/
namespace Talmud.StandingBeforeATorahScroll
open Catalog

def paragraph12 : List String := ["איבעיא", "להו", "מהו", "לעמוד", "מפני", "ספר", "תורה", "ר'", "חלקיה", "ור'", "סימון", "ור'", "אלעזר", "אמרי", "קל", "וחומר", "מפני", "לומדיה", "עומדים", "מפניה", "לא", "כל", "שכן"]
def paragraph13 : List String := ["ר'", "אלעי", "ור'", "יעקב", "בר", "זבדי", "הוו", "יתבי", "חליף", "ואזיל", "ר'", "שמעון", "בר", "אבא", "וקמו", "מקמיה", "אמר", "להו", "חדא", "דאתון", "חכימי", "ואנא", "חבר", "ועוד", "כלום", "תורה", "עומדת", "מפני", "לומדיה"]

def words : List String := paragraph12 ++ paragraph13
abbrev owedStanding (honour threshold : Nat) : Prop := threshold ≤ honour
abbrev exempt (sagesBeforeAnAssociate engagedInTorah : Bool) := sagesBeforeAnAssociate || engagedInTorah

def inPassage (p : Person) : Bool :=
  if p = «rebbi-hilqiah» then decide ((words.drop 8).take 1 = ["חלקיה"]) else
  if p = «rabbi-simon» then decide ((words.drop 10).take 1 = ["סימון"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 12).take 2 = ["אלעזר", "אמרי"]) else
  if p = «rabbi-yaakov-b-zavdi» then decide ((words.drop 26).take 3 = ["יעקב", "בר", "זבדי"]) else
  if p = «rabbi-shimon-b-abba» then decide ((words.drop 34).take 3 = ["שמעון", "בר", "אבא"]) else
  false

theorem textualCase (l s t : Nat) :
    (inPassage «rebbi-hilqiah» = true ∧
     inPassage «rabbi-simon» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yaakov-b-zavdi» = true ∧
     inPassage «rabbi-shimon-b-abba» = true ∧
     (words.drop 16).take 7 = ["מפני", "לומדיה", "עומדים", "מפניה", "לא", "כל", "שכן"]) ∧
    (owedStanding l t → l ≤ s → owedStanding s t) := by
  refine ⟨by decide, ?_⟩
  unfold owedStanding
  omega

theorem consequence (a b : Bool) :
    (inPassage «rebbi-hilqiah» = true ∧
     inPassage «rabbi-simon» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yaakov-b-zavdi» = true ∧
     inPassage «rabbi-shimon-b-abba» = true ∧
     (words.drop 41).take 11 = ["חדא", "דאתון", "חכימי", "ואנא", "חבר", "ועוד", "כלום", "תורה", "עומדת", "מפני", "לומדיה"]) ∧
    (exempt a b = false ↔ a = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.StandingBeforeATorahScroll

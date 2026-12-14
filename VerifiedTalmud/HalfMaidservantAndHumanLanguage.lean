import VerifiedTalmud.Catalog
/-! 11a:13–14. The first flag says the Torah speaks in human language, the second that another verse already covers the case so the doubling is free for exposition. Rabbi Yishmael reads the doubling as ordinary speech; it is expounded only when one of these conditions fails. The first flag says the doubling is expounded, the second that she is betrothed to a Hebrew slave. Since “because she was not free” already covers the case, the doubling teaches that she is half maidservant and half free. -/
namespace Talmud.HalfMaidservantAndHumanLanguage
open Catalog

def paragraph13 : List String := ["לר'", "ישמעאל", "בשלמא", "והפדה", "לא", "נפדתה", "כדקתני", "דברה", "תורה", "כלשון", "בני", "אדם", "אלא", "דקתני", "מאורסת", "לעבד", "עברי", "מנלן", "דכתיב", "כי", "לא", "חופשה", "מכלל", "דהוא", "חופש"]
def paragraph14 : List String := ["ר'", "אלעזר", "בן", "עזריה", "היינו", "ר\"ע", "לר'", "ישמעאל", "קאמר", "לדידי", "בעלמא", "כוותיך", "סבירא", "ליה", "דדברה", "תורה", "כלשון", "בני", "אדם", "והכא", "שאני", "מכדי", "כתיב", "ליה", "קרא", "כי", "לא", "חופשה", "והפדה", "לא", "נפדתה", "ל\"ל", "ש\"מ", "להכי", "אתא", "לחציה", "שפחה", "וחציה", "בת", "חורין"]

def words : List String := paragraph13 ++ paragraph14
abbrev doublingExpounded (humanLanguage otherVerseCovers : Bool) := !humanLanguage || otherVerseCovers
abbrev halfFreeReferent (expounded betrothedToHebrewSlave : Bool) := expounded && betrothedToHebrewSlave

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 0).take 3 = ["לר'", "ישמעאל", "בשלמא"]) else
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 25).take 5 = ["ר'", "אלעזר", "בן", "עזריה", "היינו"]) else
  if p = «rabbi-akiva» then decide ((words.drop 29).take 3 = ["היינו", "ר\"ע", "לר'"]) else
  false

theorem textualCase (h o : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 7).take 5 = ["דברה", "תורה", "כלשון", "בני", "אדם"]) ∧
    (doublingExpounded h o = false ↔ h = true ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases o <;> decide

theorem consequence (e b : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     inPassage «rabbi-elazar-b-azaryah» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 60).take 5 = ["לחציה", "שפחה", "וחציה", "בת", "חורין"]) ∧
    (halfFreeReferent e b = true ↔ e = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases b <;> decide

end Talmud.HalfMaidservantAndHumanLanguage

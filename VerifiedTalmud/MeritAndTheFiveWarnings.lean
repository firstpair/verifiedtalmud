import VerifiedTalmud.Catalog
/-! 99a:18. The teaching attributed to HaModa’i singles out Abraham’s covenant alongside four other offenses. Read each as sufficient for the stated warning. Restrict the conclusion to the listed acts. The passage makes no converse promise about everyone else. -/
namespace Talmud.MeritAndTheFiveWarnings
open Catalog

def words : List String := ["ד\"א", "כי", "דבר", "ה'", "בזה", "זה", "המגלה", "פנים", "בתורה", "ואת", "מצותו", "הפר", "זה", "המפר", "ברית", "בשר", "הכרת", "תכרת", "הכרת", "בעולם", "הזה", "תכרת", "לעולם", "הבא", "מכאן", "אמר", "רבי", "אליעזר", "המודעי", "המחלל", "את", "הקדשים", "והמבזה", "את", "המועדות", "והמפר", "בריתו", "של", "אברהם", "אבינו", "והמגלה", "פנים", "בתורה", "שלא", "כהלכה", "והמלבין", "פני", "חבירו", "ברבים", "אף", "על", "פי", "שיש", "בידו", "תורה", "ומעשים", "טובים", "אין", "לו", "חלק", "לעולם", "הבא"]

abbrev excluded116 (sacred festival covenant exposition shame : Bool) := sacred || festival || covenant || exposition || shame
abbrev despiteBoth116 (listed learning deeds : Bool) := listed && (learning && deeds)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-hamodai» then decide ((words.drop 26).take 3 = ["רבי", "אליעזר", "המודעי"]) else
  if p = «abraham» then decide ((words.drop 38).take 2 = ["אברהם", "אבינו"]) else
  false

theorem textualCase (a b c d : Bool) :
    (inPassage «rabbi-elazar-hamodai» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 29).take 11 = ["המחלל", "את", "הקדשים", "והמבזה", "את", "המועדות", "והמפר", "בריתו", "של", "אברהם", "אבינו"] ∧
     (words.drop 40).take 9 = ["והמגלה", "פנים", "בתורה", "שלא", "כהלכה", "והמלבין", "פני", "חבירו", "ברבים"]) ∧
    (excluded116 a b true c d = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem consequence (a b c d e : Bool) :
    (inPassage «rabbi-elazar-hamodai» = true ∧
     inPassage «abraham» = true ∧
     (words.drop 49).take 13 = ["אף", "על", "פי", "שיש", "בידו", "תורה", "ומעשים", "טובים", "אין", "לו", "חלק", "לעולם", "הבא"]) ∧
    (excluded116 a b c d e = true → despiteBoth116 (excluded116 a b c d e) true true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

end Talmud.MeritAndTheFiveWarnings

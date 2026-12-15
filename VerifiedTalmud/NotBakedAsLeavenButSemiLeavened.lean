import VerifiedTalmud.Catalog
/-! 53a:1–3. The first flag marks fully leavened dough, the second partially leavened dough, the third Rav Ḥisda’s reading. “It shall not be baked leavened, but matza” makes matza indispensable, so even partially leavened dough is invalid. The flags are as before. Rav Ḥisda reads: it shall not be baked leavened, but it may be partially leavened, so on his reading partially leavened dough is valid while leavened dough is still not. -/
namespace Talmud.NotBakedAsLeavenButSemiLeavened
open Catalog

def paragraph1 : List String := ["(ויקרא", "ו,", "ז)", "זאת", "תורת", "המנחה", "הקרב", "אותה", "בני", "אהרן", "לפני", "ה'", "אל", "פני", "המזבח", "והנותרת", "ממנה", "יאכלו", "אהרן", "ובניו", "מצות", "תאכל", "אמר", "ליה", "מצוה", "לא", "קא", "מיבעיא", "לי", "כי", "קא", "מיבעיא", "לי", "לעכב"]
def paragraph2 : List String := ["אמר", "ליה", "לעכב", "נמי", "כתיב", "(ויקרא", "ו,", "י)", "לא", "תאפה", "חמץ", "אלא", "מצה"]
def paragraph3 : List String := ["מתקיף", "לה", "רב", "חסדא", "ואימא", "לא", "תאפה", "חמץ", "אלא", "שיאור"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3
abbrev invalid (leavened semiLeavened hisda : Bool) : Bool := leavened || (!hisda && semiLeavened)

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 50).take 1 = ["חסדא"]) else
  false

theorem textualCase (s h : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 42).take 5 = ["לא", "תאפה", "חמץ", "אלא", "מצה"]) ∧
    (invalid false true false = true ∧ invalid true s h = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases h <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 51).take 6 = ["ואימא", "לא", "תאפה", "חמץ", "אלא", "שיאור"]) ∧
    (invalid false true true = false ∧ invalid true s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.NotBakedAsLeavenButSemiLeavened

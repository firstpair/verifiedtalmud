import VerifiedTalmud.Catalog
/-! 9b:21–23. Rabbi Yoḥanan praises one who joins the evening redemption blessing to the evening prayer, so the verse would interrupt there too. The first flag says the prayer follows the redemption blessing, the second that the verse counts as part of the prayer. Since the Sages fixed it in the prayer, it is like an extended prayer and does not interrupt. Rabbi Elazar’s alternative, to say it only at the afternoon prayer, avoids the problem because there the prayer does not follow redemption; ר״א here is Rabbi Elazar, written out in the next paragraph. -/
namespace Talmud.ElazarOpenMyLipsPlacement
open Catalog

def paragraph21 : List String := ["והא", "אמר", "ר'", "יוחנן", "איזהו", "בן", "העוה\"ב", "זהו", "הסומך", "גאולה", "של", "ערבית", "לתפלה", "של", "ערבית"]
def paragraph22 : List String := ["אלא", "א\"ר", "אלעזר", "תהא", "בתפלת", "המנחה"]
def paragraph23 : List String := ["רב", "אשי", "אמר", "אפי'", "תימא", "אכולהו", "וכיון", "דקבעוה", "רבנן", "בתפלה", "כתפלה", "אריכתא", "דמיא"]

def words : List String := paragraph21 ++ paragraph22 ++ paragraph23
abbrev breaksJuxtaposition (prayerFollowsRedemption verseIsPartOfPrayer : Bool) : Bool := prayerFollowsRedemption && !verseIsPartOfPrayer

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 4 = ["והא", "אמר", "ר'", "יוחנן"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 16).take 3 = ["א\"ר", "אלעזר", "תהא"]) else
  if p = «rav-ashi» then decide ((words.drop 21).take 3 = ["רב", "אשי", "אמר"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 7).take 8 = ["זהו", "הסומך", "גאולה", "של", "ערבית", "לתפלה", "של", "ערבית"]) ∧
    (breaksJuxtaposition true false = true ∧ breaksJuxtaposition false v = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 31).take 3 = ["כתפלה", "אריכתא", "דמיא"]) ∧
    (breaksJuxtaposition true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ElazarOpenMyLipsPlacement

import VerifiedTalmud.Catalog
/-! 84a:3. The first flag marks a male partner, the second a hermaphrodite. Rabbi Eliezer treats the hermaphrodite as a male for liability to stoning. Rabbi Eliezer is the Tanna of the mishna (ben Hyrcanus). The baraita’s narrator, written א"ר, is left unnamed. His colleagues crowded him like the fowl of Bet Bukya and let him learn only one thing of our mishna: the ruling on the hermaphrodite. The list models that single lesson. -/
namespace Talmud.HermaphroditeStonedAsAMale
open Catalog

def words : List String := ["ר'", "אליעזר", "אומר", "חייבין", "עליו", "סקילה", "כזכר:", "תניא", "א\"ר", "כשהלכתי", "ללמוד", "תורה", "אצל", "ר'", "אלעזר", "בן", "שמוע", "חברו", "עלי", "תלמידיו", "כתרנגולים", "של", "בית", "בוקיא", "ולא", "הניחוני", "ללמוד", "אלא", "דבר", "אחד", "במשנתינו", "רבי", "אליעזר", "אומר", "אנדרוגינוס", "חייבין", "עליו", "סקילה", "כזכר:"]

abbrev stonedAsMale (male hermaphrodite : Bool) := male || hermaphrodite
abbrev lessonsLearned : List String := ["hermaphrodite"]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 31).take 4 = ["רבי", "אליעזר", "אומר", "אנדרוגינוס"]) else
  if p = «rabbi-elazar-b-shamua» then decide ((words.drop 14).take 3 = ["אלעזר", "בן", "שמוע"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 33).take 5 = ["אומר", "אנדרוגינוס", "חייבין", "עליו", "סקילה"]) ∧
    (stonedAsMale m true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-elazar-b-shamua» = true ∧
     (words.drop 24).take 7 = ["ולא", "הניחוני", "ללמוד", "אלא", "דבר", "אחד", "במשנתינו"]) ∧
    (lessonsLearned.length = 1 ∧ lessonsLearned.head? = some "hermaphrodite") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HermaphroditeStonedAsAMale

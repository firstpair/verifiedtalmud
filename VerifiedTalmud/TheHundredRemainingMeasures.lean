import VerifiedTalmud.Catalog
/-! 22b:3. Under Rabbi Eliezer’s proposal a se’a is removed after one fell among a hundred. This restores the original volume. It does not by arithmetic alone identify the material removed or settle the handling precautions. Ulla’s continuation considers adding impure produce later. In common small units suppose the apparent pure excess is positive and a residue of the same kind joins the addition. Compute exactly when the apparent strict majority is lost. -/
namespace Talmud.TheHundredRemainingMeasures
open Catalog

def words : List String := ["ותני", "עלה", "אותן", "חולין"]
def context22bp1 : List String := ["למאה", "חולין", "טהורין", "רבי", "אליעזר", "אומר", "תירום", "ותרקב", "שאני", "אומר", "היא", "סאה", "שנפלה", "היא", "סאה", "שעלתה"]
def context23ap1 : List String := ["לר'", "אליעזר", "מה", "תהא", "עליהן", "יאכלו", "נקודין", "או", "קליות", "או", "ילושו", "במי", "פירות", "או", "תתחלק", "לעיסות", "ובלבד", "שלא", "יהא", "כביצה", "במקום", "אחד", "ואמר", "עולא", "מה", "טעם", "גזירה", "שמא", "יביא", "קב", "חולין", "טמאים", "ממקום", "אחר", "וקב", "ועוד", "ממין", "זה", "סבר", "איבטלינהו", "ברובא", "וכיון", "דאיכא", "האי", "משהו", "מצא", "מין", "את", "מינו", "וניעור"]
def context22bp2 : List String := ["וחכמים", "אומרים", "תעלה", "ותיאכל", "ניקודים", "או", "קליות", "או", "תילוש", "במי", "פירות", "או", "תתחלק", "לעיסות", "ובלבד", "שלא", "יהא", "במקום", "אחד", "כביצה"]


def remainderOf (initial added lifted : Nat) := initial + added - lifted
def vulnerable (clean residue added : Nat) := added < clean ∧ clean ≤ residue + added

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context22bp1.drop 3).take 3 = ["רבי", "אליעזר", "אומר"]) else
  if p = «ulla» then decide ((context23ap1.drop 22).take 2 = ["ואמר", "עולא"]) else
  false

theorem remaining (n : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (context22bp1.drop 0).take 3 = ["למאה", "חולין", "טהורין"] ∧
     (context22bp2.drop 14).take 6 = ["ובלבד", "שלא", "יהא", "במקום", "אחד", "כביצה"] ∧
     (words.drop 0).take 4 = ["ותני", "עלה", "אותן", "חולין"]) ∧
    (remainderOf n 1 1 = n ∧ remainderOf 100 1 1 = 100) := by
  refine ⟨by decide, ?_⟩
  unfold remainderOf
  omega

theorem residual (p r a : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «ulla» = true ∧
     (context23ap1.drop 41).take 4 = ["וכיון", "דאיכא", "האי", "משהו"] ∧
     (words.drop 2).take 2 = ["אותן", "חולין"]) ∧
    (vulnerable p r a ↔ a < p ∧ p - a ≤ r) := by
  refine ⟨by decide, ?_⟩
  unfold vulnerable
  omega

end Talmud.TheHundredRemainingMeasures

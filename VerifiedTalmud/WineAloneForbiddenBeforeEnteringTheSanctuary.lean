import VerifiedTalmud.Catalog
/-! 4a:4–5. The flags mark wine, another intoxicating food or drink, and Rabbi Yehuda’s view. By the analogy of “strong drink”, only wine is forbidden to one entering the Sanctuary. Rabbi Shimon (ר״ש in a baraita context) is taken to be Rabbi Shimon bar Yoḥai. With the same flags: Rabbi Yehuda makes one liable even for dried figs of Ke’ila, honey or milk, which intoxicate; the derivation excludes his view. -/
namespace Talmud.WineAloneForbiddenBeforeEnteringTheSanctuary
open Catalog

def paragraph4 : List String := ["ור\"ש", "היינו", "טעמא", "דכתב", "שכר", "לאלופי", "שכר", "שכר", "למקדש", "דכתיב", "(ויקרא", "י,", "ט)", "יין", "ושכר", "אל", "תשת", "אתה", "ובניך", "אתך", "מה", "גבי", "נזיר", "יין", "הוא", "דליתסר", "אבל", "שאר", "משקין", "לא", "אף", "גבי", "מקדש", "נמי", "יין", "הוא", "דליתסר", "אבל", "שאר", "משקין", "המשתכרין", "לא"]
def paragraph5 : List String := ["ולאפוקי", "מדר'", "יהודה", "דתניא", "ר'", "יהודה", "אומר", "אכל", "דבילה", "קעילית", "ושתה", "דבש", "וחלב", "ונכנס", "למקדש", "חייב"]

def words : List String := paragraph4 ++ paragraph5
abbrev liableInSanctuary (wine otherIntoxicant yehudaView : Bool) := wine || (yehudaView && otherIntoxicant)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 1 = ["ור\"ש"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 46).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase (o y : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 20).take 10 = ["מה", "גבי", "נזיר", "יין", "הוא", "דליתסר", "אבל", "שאר", "משקין", "לא"]) ∧
    (liableInSanctuary true o y = true ∧ liableInSanctuary false true false = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases y <;> decide

theorem consequence (y : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 49).take 9 = ["אכל", "דבילה", "קעילית", "ושתה", "דבש", "וחלב", "ונכנס", "למקדש", "חייב"]) ∧
    (liableInSanctuary false true true = true ∧ liableInSanctuary false false y = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.WineAloneForbiddenBeforeEnteringTheSanctuary

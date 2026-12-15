import VerifiedTalmud.Catalog
/-! 71a:8–10. The first flag says the buyer is a righteous convert, the second that he is a resident alien. Rabbi says he does not know what the convert of the sale and the settler of the interest law refer to. Not only to a righteous convert but even to a resident alien. רבי is Rabbi Yehuda HaNasi. -/
namespace Talmud.SoldToARighteousConvertOrASettler
open Catalog

def paragraph8 : List String := ["תניא", "רבי", "אומר", "גר", "צדק", "האמור", "לענין", "מכירה", "וגר", "תושב", "האמור", "לענין", "רבית", "איני", "יודע", "מה", "הוא"]
def paragraph9 : List String := ["גר", "צדק", "האמור", "לענין", "מכירה", "דכתיב", "(ויקרא", "כה,", "לט)", "וכי", "ימוך", "אחיך", "עמך", "ונמכר", "לך", "ולא", "לך", "אלא", "לגר", "שנא'", "(ויקרא", "כה,", "מז)", "לגר"]
def paragraph10 : List String := ["ולא", "לגר", "צדק", "אלא", "לגר", "תושב", "שנא'", "(ויקרא", "כה,", "מז)", "לגר", "תושב", "משפחת", "גר", "זה", "הנכרי", "כשהוא", "אומר", "או", "לעקר", "זה", "הנמכר", "לעבודת", "כוכבים", "עצמה"]

def words : List String := paragraph8 ++ paragraph9 ++ paragraph10
abbrev soldTo (righteousConvert settler : Bool) : Bool := righteousConvert || settler

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 1).take 1 = ["רבי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 3).take 14 = ["גר", "צדק", "האמור", "לענין", "מכירה", "וגר", "תושב", "האמור", "לענין", "רבית", "איני", "יודע", "מה", "הוא"]) ∧
    (soldTo true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 41).take 6 = ["ולא", "לגר", "צדק", "אלא", "לגר", "תושב"]) ∧
    (soldTo false s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SoldToARighteousConvertOrASettler

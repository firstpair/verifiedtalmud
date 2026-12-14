import VerifiedTalmud.Catalog
/-! 15a:1. Without the conjunction before “bow”, the ministers would only bow, as the first reading held; the second input, the kings’ rising, does not change their count. Rabbi Zeira (or, some say, Rabbi Shmuel bar Naḥmani) reads the conjunction as adding bowing to rising: both acts. The two names are an alternative attribution of one objection; both are listed. -/
namespace Talmud.MinistersRiseAndBow
open Catalog

def words : List String := ["לבזה", "נפש", "למתעב", "גוי", "לעבד", "מושלים", "מלכים", "יראו", "וקמו", "ושרים", "בהשתחויה", "דכתיב", "שרים", "וישתחוו", "מתקיף", "לה", "רבי", "זירא", "ואיתימא", "רבי", "שמואל", "בר", "נחמני", "אי", "הוה", "כתיב", "ושרים", "ישתחוו", "כדקאמרת", "השתא", "דכתיב", "שרים", "וישתחוו", "הא", "והא", "עבוד"]

abbrev ministersActs (andBeforeBow kingsArise : Bool) : Nat := (if andBeforeBow then 1 else 0) + 1

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 14).take 4 = ["מתקיף", "לה", "רבי", "זירא"]) else
  if p = «rabbi-shmuel-b-nahmani» then decide ((words.drop 19).take 4 = ["רבי", "שמואל", "בר", "נחמני"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 23).take 6 = ["אי", "הוה", "כתיב", "ושרים", "ישתחוו", "כדקאמרת"]) ∧
    (ministersActs false k = 1) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (k : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-shmuel-b-nahmani» = true ∧
     (words.drop 29).take 7 = ["השתא", "דכתיב", "שרים", "וישתחוו", "הא", "והא", "עבוד"]) ∧
    (ministersActs true k = 2) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.MinistersRiseAndBow

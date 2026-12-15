import VerifiedTalmud.Catalog
/-! 32b:17–18. A baraita in accordance with Rabbi Yoḥanan: the verse speaks of blemished animals, that they are redeemed. The flag marks the later verse, Leviticus 27:27. The non-kosher animal is already stated in “If it be of an impure animal, he shall redeem it according to your valuation.” -/
namespace Talmud.BlemishedOrNonKosherRedeemed
open Catalog

def paragraph17 : List String := ["תניא", "כותיה", "דרבי", "יוחנן", "(ויקרא", "כז,", "ט)", "אם", "בהמה", "אשר", "יקריבו", "ממנה", "בבעלי", "מומין", "שיפדו", "הכתוב", "מדבר"]
def paragraph18 : List String := ["אתה", "אומר", "בבעלי", "מומין", "או", "אינו", "אלא", "בבהמה", "טמאה", "כשהוא", "אומר", "(ויקרא", "כז,", "כז)", "אם", "בבהמה", "טמאה", "ופדה", "בערכך", "הרי", "בהמה", "טמאה", "אמור"]

def words : List String := paragraph17 ++ paragraph18
abbrev verseSubject (leviticus27_27 : Bool) : String := if leviticus27_27 then "non-kosher" else "blemished"
abbrev redeemable (blemished nonKosher : Bool) : Bool := blemished || nonKosher

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 2 = ["דרבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 12).take 5 = ["בבעלי", "מומין", "שיפדו", "הכתוב", "מדבר"]) ∧
    (verseSubject false = "blemished" ∧ redeemable true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 31).take 5 = ["אם", "בבהמה", "טמאה", "ופדה", "בערכך"]) ∧
    (verseSubject true = "non-kosher" ∧ redeemable false true = true ∧ redeemable false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BlemishedOrNonKosherRedeemed

import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 33a:16–17. Fates: 1 burial, 2 redemption. Reish Lakish (ר"ל) cites this baraita reversed: unblemished and blemished alike are buried. Unblemished are buried, blemished redeemed. ר"ש in the baraita is taken as Rabbi Shimon bar Yoḥai. -/
namespace Talmud.DeadOfferingsBuriedOrRedeemed
open Catalog

def paragraph16 : List String := ["ר\"ל", "מיפך", "אפיך", "והכי", "מותיב", "ממכילתא", "אחריתי", "מתו", "בין", "תמימין", "בין", "בעלי", "מומין", "יקברו"]
def paragraph17 : List String := ["ר\"ש", "אומר", "תמימים", "יקברו", "ובעלי", "מומין", "יפדו", "תיובתא", "דרבי", "יוחנן", "מסיפא"]

def words : List String := paragraph16 ++ paragraph17
abbrev fate (simeon unblemished : Bool) : Nat := if simeon && !unblemished then 2 else 1

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 0).take 2 = ["ר\"ל", "מיפך"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 14).take 2 = ["ר\"ש", "אומר"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((paragraph17.drop 7).take 3 = ["תיובתא", "דרבי", "יוחנן"]) else
  false

theorem textualCase  :
    (participant «rabbi-yochanan-b-napacha» = true) ∧
    ((inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 7).take 7 = ["מתו", "בין", "תמימין", "בין", "בעלי", "מומין", "יקברו"]) ∧
    (fate false true = 1 ∧ fate false false = 1)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «rabbi-yochanan-b-napacha» = true) ∧
    ((inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 14).take 7 = ["ר\"ש", "אומר", "תמימים", "יקברו", "ובעלי", "מומין", "יפדו"]) ∧
    (fate true true = 1 ∧ fate true false = 2)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DeadOfferingsBuriedOrRedeemed

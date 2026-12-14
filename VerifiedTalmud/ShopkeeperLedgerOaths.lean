import VerifiedTalmud.Catalog
/-! 47b:7–8. Let w be the disputed wage. The shopkeeper and the workers each collect it once. The flags mark an oath to the shopkeeper and an oath to the employer. The Gemara infers from the wording that the second is not required. -/
namespace Talmud.ShopkeeperLedgerOaths
open Catalog

def paragraph7 : List String := ["והחנוני", "על", "פינקסו", "כו':", "תניא", "אמר", "רבי", "טורח", "שבועה", "זו", "למה", "א\"ל", "ר'", "חייא", "(בר", "אבא)", "תנינא", "שניהם", "נשבעין", "ונוטלין", "מבעל", "הבית"]
def paragraph8 : List String := ["קיבלה", "מיניה", "או", "לא", "קיבלה", "מיניה", "ת\"ש", "דתניא", "רבי", "אומר", "פועלין", "נשבעין", "לחנוני", "ואם", "איתא", "לבעל", "הבית", "מיבעי", "ליה"]

def words : List String := paragraph7 ++ paragraph8
abbrev rabbiOath (toShop toOwner : Bool) := toShop && !toOwner

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 5).take 3 = ["אמר", "רבי", "טורח"]) else
  false

theorem textualCase (c s w : Nat) :
    (inPassage «rabi» = true ∧
     (words.drop 17).take 5 = ["שניהם", "נשבעין", "ונוטלין", "מבעל", "הבית"]) ∧
    (c = w → s = w → c + s = 2*w) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s o : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 30).take 5 = ["רבי", "אומר", "פועלין", "נשבעין", "לחנוני"] ∧
     (words.drop 35).take 6 = ["ואם", "איתא", "לבעל", "הבית", "מיבעי", "ליה"]) ∧
    (rabbiOath s o = true ↔ s = true ∧ o = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases o <;> decide

end Talmud.ShopkeeperLedgerOaths

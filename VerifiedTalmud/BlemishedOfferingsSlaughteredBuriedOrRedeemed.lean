import VerifiedTalmud.Catalog
/-! 19b:9–11. The flags mark that we follow Rabbi and that the blemished animals were slaughtered. Rabbi says they are buried. Rav Pappa says this is a difference between Rabbi and the first tanna of the mishna. Rabbi is Rabbi Yehuda HaNasi. The flags are as before. The Rabbis say they are redeemed. -/
namespace Talmud.BlemishedOfferingsSlaughteredBuriedOrRedeemed
open Catalog

def paragraph9 : List String := ["רב", "פפא", "אמר", "קדשי", "מזבח", "תמימין", "ונעשו", "בעלי", "מומין", "ועבר", "ושחטן", "איכא", "בינייהו"]
def paragraph10 : List String := ["והתניא", "קדשי", "מזבח", "תמימין", "ונעשו", "בעלי", "מומין", "ועבר", "ושחטן", "רבי", "אומר", "יקברו"]
def paragraph11 : List String := ["וחכ\"א", "יפדו"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev buried (rabiView slaughtered : Bool) : Bool := rabiView && slaughtered
abbrev redeemed (rabiView slaughtered : Bool) : Bool := !rabiView && slaughtered

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 2 = ["רב", "פפא"]) else
  if p = «rabi» then decide ((words.drop 22).take 1 = ["רבי"]) else
  false

theorem textualCase (r s : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 22).take 3 = ["רבי", "אומר", "יקברו"]) ∧
    (buried r s = true ↔ r = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

theorem consequence (r s : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 26).take 1 = ["יפדו"]) ∧
    (redeemed r s = true ↔ r = false ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

end Talmud.BlemishedOfferingsSlaughteredBuriedOrRedeemed

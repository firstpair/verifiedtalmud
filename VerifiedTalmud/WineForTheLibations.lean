import VerifiedTalmud.Catalog
/-! 86b:11–12. Ranks: 1 for the first places, 2 for the second, 3 for any other land, all of which were valid. The flags mark Rabbi’s view (Yehuda HaNasi) and old wine. Rabbi forbids it; the Rabbis deem it valid. -/
namespace Talmud.WineForTheLibations
open Catalog

def paragraph11 : List String := ["מתני׳", "מאין", "היו", "מביאין", "את", "היין", "קדוחים", "ועטולין", "אלפא", "ליין", "שניה", "להן", "בית", "רימה", "ובית", "לבן", "בהר", "וכפר", "סיגנא", "בבקעה", "כל", "ארצות", "היו", "כשרות", "אלא", "מיכן", "היו", "מביאין"]
def paragraph12 : List String := ["אין", "מביאין", "לא", "מבית", "הזבלים", "ולא", "מבית", "השלחים", "ולא", "ממה", "שנזרע", "ביניהן", "ואם", "הביא", "כשר", "אין", "מביאין", "הליסטיון", "ואם", "הביא", "כשר", "אין", "מביאין", "ישן", "דברי", "רבי", "וחכמים", "מכשירין", "אין", "מביאין", "לא", "מתוק", "ולא", "מעושן", "ולא", "מבושל", "ואם", "הביא", "פסול", "ואין", "מביאין", "מן", "הדליות", "אלא", "מן", "הרגליות", "ומן", "הכרמים", "העבודין"]

def words : List String := paragraph11 ++ paragraph12
abbrev rank (place : String) : Nat := if place = "Keduhim" ∨ place = "Attulin" then 1 else if place = "Beit Rima" ∨ place = "Beit Lavan" ∨ place = "Kfar Signa" then 2 else 3
abbrev oldWineAllowed (rabbiView old : Bool) : Bool := !old || !rabbiView

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 53).take 1 = ["רבי"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 6).take 10 = ["קדוחים", "ועטולין", "אלפא", "ליין", "שניה", "להן", "בית", "רימה", "ובית", "לבן"]) ∧
    (rank "Keduhim" = 1 ∧ rank "Beit Lavan" = 2 ∧ rank "Kfar Signa" = 2 ∧ rank "Jericho" = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (o r : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 49).take 7 = ["אין", "מביאין", "ישן", "דברי", "רבי", "וחכמים", "מכשירין"]) ∧
    (oldWineAllowed true true = false ∧ oldWineAllowed false o = true ∧ oldWineAllowed r false = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases r <;> decide

end Talmud.WineForTheLibations

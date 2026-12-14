import VerifiedTalmud.Catalog
/-! 49a:3. The half taken against collateral survives on his view; the unsecured half is cancelled on any view. On Rabbi’s view the collateral serves only as a reminder of the transaction. -/
namespace Talmud.SabbaticalAndTheSecuredHalf
open Catalog

def words : List String := ["לא", "מאי", "אינו", "משמט", "דקאמר", "רבן", "שמעון", "בן", "גמליאל", "להך", "פלגא", "דנקיט", "עליה", "משכון", "מכלל", "דרבי", "יהודה", "הנשיא", "סבר", "להך", "פלגא", "דנקיט", "עליה", "משכון", "נמי", "משמט", "אלא", "משכון", "דנקיט", "למה", "ליה", "לזכרון", "דברים", "בעלמא"]

abbrev cancelled (securedHalf rabbiView : Bool) := !securedHalf || rabbiView
abbrev memorandumOnly (rabbiView cancelsSecured : Bool) := rabbiView && cancelsSecured

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 5).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  if p = «rabi» then decide ((words.drop 15).take 3 = ["דרבי", "יהודה", "הנשיא"]) else
  false

theorem textualCase (v : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 4).take 10 = ["דקאמר", "רבן", "שמעון", "בן", "גמליאל", "להך", "פלגא", "דנקיט", "עליה", "משכון"]) ∧
    (cancelled true false = false ∧ cancelled false v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

theorem consequence (c : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 31).take 3 = ["לזכרון", "דברים", "בעלמא"]) ∧
    (memorandumOnly true (cancelled true true) = true ∧ memorandumOnly false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.SabbaticalAndTheSecuredHalf

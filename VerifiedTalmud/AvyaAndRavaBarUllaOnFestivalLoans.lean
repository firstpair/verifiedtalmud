import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 148b:12–13. The lender must say “I release it”; if the borrower answers “nevertheless,” he may accept it. The first flag marks the borrower’s insistence. Rav Avya would take collateral; Rabbah bar Ulla (catalog rava-bar-ulla, which also covers רבה בר עולא) used an artifice. -/
namespace Talmud.AvyaAndRavaBarUllaOnFestivalLoans
open Catalog

def paragraph12 : List String := ["ואם", "אמר", "לו", "אעפ\"כ", "יקבל", "ממנו", "משום", "שנאמר", "(דברים", "טו,", "ב)", "וזה", "דבר", "השמטה"]
def paragraph13 : List String := ["רב", "אויא", "שקיל", "משכונא", "רבה", "בר", "עולא", "מערים", "איערומי:"]

def words : List String := paragraph12 ++ paragraph13
abbrev accepts (debtorInsists : Bool) (sabbaticalYear : Bool) : Bool := !sabbaticalYear || debtorInsists
abbrev method (p : Person) : String := if p = «rav-avya» then "takes collateral" else if p = «rava-bar-ulla» then "uses an artifice" else "none"

def inPassage (p : Person) : Bool :=
  if p = «rav-avya» then decide ((words.drop 14).take 2 = ["רב", "אויא"]) else
  if p = «rava-bar-ulla» then decide ((words.drop 18).take 3 = ["רבה", "בר", "עולא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-avya» = true ∧
     inPassage «rava-bar-ulla» = true ∧
     (words.drop 0).take 6 = ["ואם", "אמר", "לו", "אעפ\"כ", "יקבל", "ממנו"]) ∧
    (accepts d true = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rav-avya» = true ∧
     inPassage «rava-bar-ulla» = true ∧
     (words.drop 14).take 9 = ["רב", "אויא", "שקיל", "משכונא", "רבה", "בר", "עולא", "מערים", "איערומי:"]) ∧
    (method «rav-avya» = "takes collateral" ∧ method «rava-bar-ulla» = "uses an artifice") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AvyaAndRavaBarUllaOnFestivalLoans

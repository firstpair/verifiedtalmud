import VerifiedTalmud.Catalog
/-! 78a:19. The derivation continues on 78b. If the injured person walks and survives, there is no subsequent death to account for. Assume an initial prognosis of death and a later fatal relapse. The intervening ability to walk supplies the additional case for exemption. -/
namespace Talmud.RecoveryBeforeTheRelapse
open Catalog

def words : List String := ["גמ׳", "תנו", "רבנן", "את", "זו", "דרש", "רבי", "נחמיה", "(שמות", "כא,", "יט)", "אם", "יקום", "והתהלך", "בחוץ"]

abbrev extra150 (walks laterDies : Bool) := walks && laterDies

def inPassage (p : Person) : Bool :=
  if p = «rabbi-nehemiyah» then decide ((words.drop 6).take 2 = ["רבי", "נחמיה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 3).take 5 = ["את", "זו", "דרש", "רבי", "נחמיה"] ∧
     (words.drop 11).take 4 = ["אם", "יקום", "והתהלך", "בחוץ"]) ∧
    (extra150 true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-nehemiyah» = true ∧
     (words.drop 11).take 4 = ["אם", "יקום", "והתהלך", "בחוץ"]) ∧
    (extra150 w true = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.RecoveryBeforeTheRelapse

import VerifiedTalmud.Catalog
/-! 135a:11–12. Rabbi Elazar’s restriction is classified as rabbinic. In the hypothetical after shearing, the wool itself still belongs to the treasury. The suggested obligation would require redeeming the wool first. This explains why the exemption is informative. It does not establish such an obligation. -/
namespace Talmud.MaintenanceFlockAndRedeemingWool
open Catalog

def paragraph11 : List String := ["והאמר", "ר\"א", "קדשי", "בדק", "הבית", "אסורים", "בגיזה", "ועבודה", "מדרבנן", "סלקא", "דעתך", "אמינא", "הואיל", "ומדאורייתא", "בני", "גיזה", "נינהו", "היכא", "דגזז", "ליה", "ליתיב", "ליה"]
def paragraph12 : List String := ["והא", "קדיש", "לה", "סד\"א", "לפרוק", "וליתיב", "ליה"]

def words : List String := paragraph11 ++ paragraph12
abbrev proposed147 (eligible redeemed : Bool) := eligible && redeemed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 1).take 1 = ["ר\"א"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 2).take 7 = ["קדשי", "בדק", "הבית", "אסורים", "בגיזה", "ועבודה", "מדרבנן"] ∧
     (words.drop 12).take 5 = ["הואיל", "ומדאורייתא", "בני", "גיזה", "נינהו"]) ∧
    (proposed147 e false = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 22).take 7 = ["והא", "קדיש", "לה", "סד\"א", "לפרוק", "וליתיב", "ליה"]) ∧
    (proposed147 true r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.MaintenanceFlockAndRedeemingWool

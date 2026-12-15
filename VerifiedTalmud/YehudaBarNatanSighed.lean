import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 60a:18. Yehuda bar Natan sighed; he was told that one who fears invites suffering upon himself (Job 3:25). The flags mark fear and that the fear concerns Torah study. Rav Hamnuna is not named because the catalog does not settle which Rav Hamnuna. The verse praising constant fear refers to matters of Torah. Fear about Torah does not invite suffering, whatever else holds. -/
namespace Talmud.YehudaBarNatanSighed
open Catalog

def words : List String := ["יהודה", "בר", "נתן", "הוה", "שקיל", "ואזיל", "בתריה", "דרב", "המנונא", "אתנח", "אמר", "ליה", "יסורים", "בעי", "ההוא", "גברא", "לאתויי", "אנפשיה", "דכתיב", "(איוב", "ג,", "כה)", "כי", "פחד", "פחדתי", "ויאתיני", "ואשר", "יגורתי", "יבא", "לי", "והא", "כתיב", "אשרי", "אדם", "מפחד", "תמיד", "ההוא", "בדברי", "תורה", "כתיב:"]

abbrev invitesSuffering (fearful aboutTorah : Bool) : Bool := fearful && !aboutTorah
abbrev sigher : Person := «yehuda-b-natan»

def inPassage (p : Person) : Bool :=
  if p = «yehuda-b-natan» then decide ((words.drop 0).take 3 = ["יהודה", "בר", "נתן"]) else
  false

theorem textualCase  :
    (inPassage «yehuda-b-natan» = true ∧
     (words.drop 12).take 6 = ["יסורים", "בעי", "ההוא", "גברא", "לאתויי", "אנפשיה"]) ∧
    (sigher = «yehuda-b-natan» ∧ invitesSuffering true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «yehuda-b-natan» = true ∧
     (words.drop 32).take 7 = ["אשרי", "אדם", "מפחד", "תמיד", "ההוא", "בדברי", "תורה"]) ∧
    (invitesSuffering f true = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.YehudaBarNatanSighed

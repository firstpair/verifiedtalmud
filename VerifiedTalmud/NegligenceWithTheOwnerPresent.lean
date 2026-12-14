import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 97a:11–12. The second flag is the owner working together with the renters, which exempts them even for negligence. The first flag is the view that negligence with the owner present is exempt. -/
namespace Talmud.NegligenceWithTheOwnerPresent
open Catalog

def paragraph11 : List String := ["מרימר", "בר", "חנינא", "אוגר", "כודנייתא", "בי", "חוזאי", "נפק", "לדלויי", "טעונה", "בהדייהו", "פשעו", "בה", "ומית", "אתו", "לקמיה", "דרבא", "חייבינהו", "אמרו", "ליה", "רבנן", "לרבא", "פשיעה", "בבעלים", "היא", "איכסיף", "לסוף", "איגלאי", "מילתא", "דלמיסר", "טעונה", "הוא", "דנפק"]
def paragraph12 : List String := ["הניחא", "למאן", "דאמר", "פשיעה", "בבעלים", "פטור", "משום", "הכי", "איכסיף", "אלא", "למאן", "דאמר", "חייב", "אמאי", "איכסיף"]

def words : List String := paragraph11 ++ paragraph12
abbrev liable (negligent ownerWithIt : Bool) := negligent && !ownerWithIt
abbrev rulingMistaken (viewExempts ownerWithIt : Bool) := viewExempts && ownerWithIt

def inPassage (p : Person) : Bool :=
  if p = «mareimar-b-hanina» then decide ((words.drop 0).take 3 = ["מרימר", "בר", "חנינא"]) else
  if p = «rava» then decide ((words.drop 20).take 2 = ["רבנן", "לרבא"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «mareimar-b-hanina» = true ∧
     inPassage «rava» = true ∧
     (words.drop 22).take 4 = ["פשיעה", "בבעלים", "היא", "איכסיף"]) ∧
    (liable true o = false ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (v : Bool) :
    (inPassage «mareimar-b-hanina» = true ∧
     inPassage «rava» = true ∧
     (words.drop 34).take 8 = ["למאן", "דאמר", "פשיעה", "בבעלים", "פטור", "משום", "הכי", "איכסיף"]) ∧
    (rulingMistaken v true = true ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.NegligenceWithTheOwnerPresent

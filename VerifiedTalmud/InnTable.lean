import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 107b:17–19. Two travelers with separate portions of meat and cheese at one table. Specialize Shmuel’s reading to this case. A change of origin alone cannot establish acquaintance or its absence. -/
namespace Talmud.InnTable
open Catalog

def permits (speaker : Person) (known : Prop) (_north _south : Bool) :=
  speaker = «shmuel-(amora)» ∧ ¬known
def attribution17 : List String := ["רשבג\"א", "שני", "אכסנאין", "אוכלין", "על", "שולחן", "וכו':", "אמר", "רב", "חנן", "בר", "אמי", "אמר", "שמואל", "לא", "שנו", "אלא", "שאין", "מכירין", "זה", "את", "זה", "אבל", "מכירין", "זה", "את", "זה", "אסור"]
def attribution18 : List String := ["תניא", "נמי", "הכי", "רבן", "שמעון", "בן", "גמליאל", "אומר", "ב'", "אכסנאים", "שנתארחו", "לפונדק", "אחד", "זה", "בא", "מן", "הצפון", "וזה", "בא", "מן", "הדרום", "זה", "בא", "בחתיכתו", "וזה", "בא", "בגבינתו", "אוכלין", "על", "שלחן", "אחד", "זה", "בשר", "וזה", "גבינה", "ואין", "חוששין"]

def participant (p : Person) : Bool :=
  if p = «rav-hanan-b-ami» then decide ((attribution17.drop 8).take 4 = ["רב", "חנן", "בר", "אמי"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((attribution18.drop 3).take 4 = ["רבן", "שמעון", "בן", "גמליאל"]) else
  false

theorem unchanged (a b c d : Bool) (k : Prop) : (participant «rav-hanan-b-ami» = true ∧
     participant «rabban-shimon-b-gamliel-(ii)» = true) ∧
    (permits «shmuel-(amora)» k a b ↔ permits «shmuel-(amora)» k c d) := by
  refine ⟨by decide, ?_⟩
  exact Iff.rfl
theorem originsInsufficient : (participant «rav-hanan-b-ami» = true ∧
     participant «rabban-shimon-b-gamliel-(ii)» = true) ∧
    (permits «shmuel-(amora)» False true true ∧ ¬permits «shmuel-(amora)» True true true) := by
  refine ⟨by decide, ?_⟩
  simp [permits]
theorem separate (k : Prop) (h : permits «shmuel-(amora)» k true true) (friends : k) : (participant «rav-hanan-b-ami» = true ∧
     participant «rabban-shimon-b-gamliel-(ii)» = true) ∧
    (False) := by
  refine ⟨by decide, ?_⟩
  exact h.2 friends

end Talmud.InnTable

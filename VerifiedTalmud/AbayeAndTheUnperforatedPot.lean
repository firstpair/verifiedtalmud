import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 70a:14–15. Abaye distinguishes Shmuel’s prohibition from an explicit report of a rabbinic sanction. Even under the constraint that a sanction presupposes a prohibition, two models with identical prohibition status can give opposite answers about the sanction. Treat the prior teaching as evidence for the prohibition, as in Abaye’s challenge. Among cases in which the prohibition holds, a stronger report containing the sanction separates precisely those cases in which the sanction differs. -/
namespace Talmud.AbayeAndTheUnperforatedPot
open Catalog

def paragraph14 : List String := ["אמר", "רב", "טביומי", "בר", "קיסנא", "אמר", "שמואל", "הזורע", "כלאים", "בעציץ", "שאינו", "נקוב", "אסור", "אמר", "אביי", "בשלמא", "אי", "אשמעינן", "לוקה", "מכת", "מרדות", "מדרבנן", "שפיר", "אלא", "אסור", "מאי", "קמ\"ל"]
def paragraph15 : List String := ["דמדרבנן", "הויא", "זריעה", "תנינא", "תרם", "משאינו", "נקוב", "על", "הנקוב", "תרומה", "ויחזור", "ויתרום:"]

def words : List String := paragraph14 ++ paragraph15
def report (ban sanction : Bool) := ban && sanction

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 6).take 1 = ["שמואל"]) else
  if p = «abaye» then decide ((words.drop 14).take 1 = ["אביי"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rebbi-tavyome» then decide ((paragraph14.drop 1).take 4 = ["רב", "טביומי", "בר", "קיסנא"]) else
  false

theorem textualCase  :
    (participant «rebbi-tavyome» = true) ∧
    ((inPassage «shmuel-(amora)» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 7).take 6 = ["הזורע", "כלאים", "בעציץ", "שאינו", "נקוב", "אסור"] ∧
     (words.drop 13).take 2 = ["אמר", "אביי"] ∧
     (words.drop 18).take 4 = ["לוקה", "מכת", "מרדות", "מדרבנן"]) ∧
    (¬ ∃ f : Bool → Bool, ∀ ban penalty, (penalty = true → ban = true) → f ban = report ban penalty)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  rintro ⟨f,h⟩; have e := (h true true (by simp)).symm.trans (h true false (by simp)); contradiction

theorem consequence (p q : Bool) :
    (participant «rebbi-tavyome» = true) ∧
    ((inPassage «shmuel-(amora)» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 23).take 4 = ["אלא", "אסור", "מאי", "קמ\"ל"] ∧
     (words.drop 27).take 4 = ["דמדרבנן", "הויא", "זריעה", "תנינא"] ∧
     (words.drop 36).take 3 = ["תרומה", "ויחזור", "ויתרום:"]) ∧
    (report true p ≠ report true q ↔ p ≠ q)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases p <;> cases q <;> decide

end Talmud.AbayeAndTheUnperforatedPot

import VerifiedTalmud.Catalog
/-! 15b:15. Rabbi Shmuel bar Rav Yitzḥak treats a recipient of even a peruta from Job as blessed. In this reading, a person who lacks that blessing cannot belong to the stated class of recipients. The universal inference permits a blessed person who received nothing from Job. It gives no converse requiring every blessing to originate in his gifts. -/
namespace Talmud.BlessingFromJob
open Catalog

def words : List String := ["(איוב", "א,", "ט)", "ויען", "השטן", "את", "ה'", "ויאמר", "החנם", "ירא", "איוב", "אלהים", "הלא", "אתה", "סכת", "בעדו", "ובעד", "ביתו", "וגו'", "מאי", "מעשה", "ידיו", "ברכת", "א\"ר", "שמואל", "בר", "רב", "יצחק", "כל", "הנוטל", "פרוטה", "מאיוב", "מתברך"]

def reading (receives blessed : Nat → Prop) := ∀ x, receives x → blessed x

def inPassage (p : Person) : Bool :=
  if p = «job-of-uz» then decide ((words.drop 31).take 1 = ["מאיוב"]) else
  if p = «rabbi-shmuel-b-yitzhak» then decide ((words.drop 24).take 4 = ["שמואל", "בר", "רב", "יצחק"]) else
  false

theorem textualCase (r b : Nat → Prop) (x : Nat) :
    (inPassage «job-of-uz» = true ∧
     inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     (words.drop 28).take 5 = ["כל", "הנוטל", "פרוטה", "מאיוב", "מתברך"]) ∧
    (reading r b → ¬ b x → ¬ r x) := by
  refine ⟨by decide, ?_⟩
  exact fun h n a => n (h x a)

theorem consequence  :
    (inPassage «job-of-uz» = true ∧
     inPassage «rabbi-shmuel-b-yitzhak» = true ∧
     (words.drop 19).take 4 = ["מאי", "מעשה", "ידיו", "ברכת"] ∧
     (words.drop 28).take 5 = ["כל", "הנוטל", "פרוטה", "מאיוב", "מתברך"]) ∧
    (∃ r b : Nat → Prop, reading r b ∧ (∃ x, r x) ∧ (∃ y, b y ∧ ¬r y)) := by
  refine ⟨by decide, ?_⟩
  exact ⟨fun x => x = 1, fun _ => True, fun _ _ => trivial, ⟨1,rfl⟩, ⟨0,trivial,by decide⟩⟩

end Talmud.BlessingFromJob

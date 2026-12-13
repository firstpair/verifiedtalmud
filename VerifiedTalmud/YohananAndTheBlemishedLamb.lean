import VerifiedTalmud.Catalog
/-! 7:10:6. In Rabbi Yoḥanan’s example the lamb is blemished, yet the person is liable. Any such case contradicts a universal requirement that liability entail fitness. The same case does not refute sufficiency of fitness. The distinction between necessity and sufficiency isolates what follows from this one example in the comparison attributed to Rabbi Hila. -/
namespace Talmud.YohananAndTheBlemishedLamb
open Catalog

def words : List String := ["רִבִּי", "יָסָא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "זִיבֵּחַ", "לָהּ", "טָלֶה", "אֶחָד", "בַעַל", "מוּם", "חַיָיב.", "מַאי", "כְדוֹן.", "כִּדְאָמַר", "רִבִּי", "הִילָא.", "לֹא", "תַעֲשׂוּן", "כֵּן", "לַיי", "אֱלֹהֵיכֶם.", "כָּלַּיי", "אֱלֹהֵיכֶם", "לֹא", "תַעֲשׂוּן", "כֵּן."]

def counterexample (fit liable : Prop) := liable ∧ ¬ fit

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 3).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 15).take 2 = ["רִבִּי", "הִילָא."]) else
  false

theorem textualCase (fit liable : Prop) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 5).take 7 = ["זִיבֵּחַ", "לָהּ", "טָלֶה", "אֶחָד", "בַעַל", "מוּם", "חַיָיב."]) ∧
    (counterexample fit liable ↔ ¬ (liable → fit)) := by
  refine ⟨by decide, ?_⟩
  unfold counterexample
  constructor
  · rintro ⟨h,n⟩ f
    exact n (f h)
  · intro h
    exact ⟨Classical.byContradiction fun n => h (fun x => False.elim (n x)),fun y => h (fun _ => y)⟩

theorem consequence (fit liable : Prop) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 17).take 5 = ["לֹא", "תַעֲשׂוּן", "כֵּן", "לַיי", "אֱלֹהֵיכֶם."] ∧
     (words.drop 22).take 5 = ["כָּלַּיי", "אֱלֹהֵיכֶם", "לֹא", "תַעֲשׂוּן", "כֵּן."]) ∧
    (counterexample fit liable → (fit → liable) ∧ ¬(liable → fit)) := by
  refine ⟨by decide, ?_⟩
  intro h
  exact ⟨fun _ => h.1,(textualCase fit liable).2.mp h⟩

end Talmud.YohananAndTheBlemishedLamb

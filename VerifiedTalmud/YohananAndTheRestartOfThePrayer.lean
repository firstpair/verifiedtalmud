import VerifiedTalmud.Catalog
/-! 5:2:7. Take the opening as position zero and the blessing of the Temple service as a later position. Under Rabbi Yoḥanan’s new moon rule, knowing where someone resumed determines whether they had stepped away. The comparison explicitly transfers the restart after stepping away. Two proposed rules that agree on that case can still disagree on where to resume if the worshipper remained standing. -/
namespace Talmud.YohananAndTheRestartOfThePrayer
open Catalog

def words : List String := ["אֵיכַן", "הוּא", "חוֹזֵר.", "כִּדָּמַר", "רִבִּי", "שִׁמְעוֹן", "בַּר", "וָוא", "בְּשֵׁם", "רִבִּי", "יוֹחָנָן", "בְּרֹאשׁ", "חוֹדֶשׁ", "אִם", "עָקַר", "אֶת", "רַגְלָיו", "חוֹזֵר", "לְכַתְּחִילָּה", "וְאִם", "לָאו", "חוֹזֵר", "לַעֲבוֹדָה.", "אַף", "הָכָא", "אִם", "עָקַר", "אֶת", "רַגְלָיו", "חוֹזֵר", "לְכַתְּחִילָּה."]

def restart (stepped : Bool) (service : Nat) := if stepped then 0 else service

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-abba» then decide ((words.drop 4).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בַּר", "וָוא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 9).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  false

theorem textualCase (s t : Bool) (k : Nat) :
    (inPassage «rabbi-shimon-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 11).take 12 = ["בְּרֹאשׁ", "חוֹדֶשׁ", "אִם", "עָקַר", "אֶת", "רַגְלָיו", "חוֹזֵר", "לְכַתְּחִילָּה", "וְאִם", "לָאו", "חוֹזֵר", "לַעֲבוֹדָה."]) ∧
    (0 < k → (restart s k = restart t k ↔ s = t)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases t <;> simp [restart] <;> omega

theorem consequence  :
    (inPassage «rabbi-shimon-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 23).take 8 = ["אַף", "הָכָא", "אִם", "עָקַר", "אֶת", "רַגְלָיו", "חוֹזֵר", "לְכַתְּחִילָּה."]) ∧
    (∃ f g : Bool → Nat, f true = restart true 1 ∧ g true = restart true 1 ∧ f false ≠ g false) := by
  refine ⟨by decide, ?_⟩
  exact ⟨fun _ => 0,fun s => restart s 1,rfl,rfl,by decide⟩

end Talmud.YohananAndTheRestartOfThePrayer

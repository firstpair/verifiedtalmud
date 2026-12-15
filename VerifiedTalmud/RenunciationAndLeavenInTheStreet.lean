import VerifiedTalmud.Catalog
/-! 2:2:14. Index the first reconciliation by the timing of renunciation relative to elimination. Keep the alternative involving sancta separate. None records the limit of the two timing cases. The suggestion concerning sancta supplies no rule for equality here. -/
namespace Talmud.RenunciationAndLeavenInTheStreet
open Catalog

def words : List String := ["לֹא", "יֵרָאֶה", "לְךָ.", "[אִית", "תַּנָּיֵי", "תַנֵּי.]", "לְךָ", "אֵין", "אַתְּ", "רוֹאֶה.", "רוֹאֶה", "אַתְּ", "בִּפְלַטֵיָא.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "אֲפִילוּ", "בִּפְלַטֵיָיא.", "מָאן", "דְּאָמַר.", "לְךָ", "אֵין", "אַתְּ", "רוֹאֶה", "רוֹאֶה", "אַתְּ", "בִּפְלַטֵיָיא.", "בְּשֶׁהֶבְקֵירוֹ", "קוֹדֵם", "לְבִיעוּרוֹ.", "מָאן", "דְּאָמַר.", "אֲפִילוּ", "בִּפְלַטֵיָא.", "בְּשֶׁהֶבְקֵירוֹ", "לְאַחַר", "בִּיעוּרוֹ.", "אָמַר", "רִבִּי", "בּוּן", "בַּר", "חִיָיה.", "תִּיפְתָּר", "בַּקֳּדָשִׁים", "וגו׳."]

abbrev street (renounce removal : Nat) : Option Bool := if renounce < removal then some true else if removal < renounce then some false else none

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abun-b-rebbi-hiyya» then decide ((words.drop 38).take 4 = ["רִבִּי", "בּוּן", "בַּר", "חִיָיה."]) else
  false

theorem textualCase (r e : Nat) :
    (inPassage «rebbi-abun-b-rebbi-hiyya» = true ∧
     (words.drop 24).take 6 = ["רוֹאֶה", "אַתְּ", "בִּפְלַטֵיָיא.", "בְּשֶׁהֶבְקֵירוֹ", "קוֹדֵם", "לְבִיעוּרוֹ."] ∧
     (words.drop 32).take 5 = ["אֲפִילוּ", "בִּפְלַטֵיָא.", "בְּשֶׁהֶבְקֵירוֹ", "לְאַחַר", "בִּיעוּרוֹ."]) ∧
    ((street r e = some true ↔ r < e) ∧ (street r e = some false ↔ e < r)) := by
  refine ⟨by decide, ?_⟩
  unfold street; by_cases h : r < e <;> by_cases g : e < r <;> simp [h,g] <;> omega

theorem consequence (r e : Nat) :
    (inPassage «rebbi-abun-b-rebbi-hiyya» = true ∧
     (words.drop 34).take 3 = ["בְּשֶׁהֶבְקֵירוֹ", "לְאַחַר", "בִּיעוּרוֹ."] ∧
     (words.drop 37).take 8 = ["אָמַר", "רִבִּי", "בּוּן", "בַּר", "חִיָיה.", "תִּיפְתָּר", "בַּקֳּדָשִׁים", "וגו׳."]) ∧
    (street r e = none ↔ r = e) := by
  refine ⟨by decide, ?_⟩
  unfold street; by_cases h : r < e <;> by_cases g : e < r <;> simp [h,g] <;> omega

end Talmud.RenunciationAndLeavenInTheStreet

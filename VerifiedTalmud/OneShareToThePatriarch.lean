import VerifiedTalmud.Catalog
/-! 5:5:3. Use two parties and count only transfers of their own shares to the Patriarch. Model the clarified wording as requiring at least one such transfer. -/
namespace Talmud.OneShareToThePatriarch
open Catalog

def words : List String := ["רִבִּי", "יְהוּדָה", "אוֹמֵר", "אֲפִילוּ", "אֶחָד", "כּוֹתֵב", "חֶלקוֹ", "לַנָּשִׂיא", "כול׳.", "כֵּינִי", "מַתְנִיתָא.", "צָרִיךְ", "לִכְתּוֹב", "חֶלְקוֹ", "לַנָּשִׂיא."]

abbrev meetsMinimum (first second : Bool) := first || second

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 0).take 2 = ["רִבִּי", "יְהוּדָה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 9 = ["רִבִּי", "יְהוּדָה", "אוֹמֵר", "אֲפִילוּ", "אֶחָד", "כּוֹתֵב", "חֶלקוֹ", "לַנָּשִׂיא", "כול׳."]) ∧
    (meetsMinimum true s = true ∧ meetsMinimum s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (f s : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 9).take 6 = ["כֵּינִי", "מַתְנִיתָא.", "צָרִיךְ", "לִכְתּוֹב", "חֶלְקוֹ", "לַנָּשִׂיא."]) ∧
    (meetsMinimum f s = false ↔ f = false ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases s <;> decide

end Talmud.OneShareToThePatriarch

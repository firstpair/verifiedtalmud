import VerifiedTalmud.Catalog
/-! 4:5:5. Compare the livelihood concern with the Sages’ alternative source. Elsewhere means adequate supplies are available from another town. Vary the need for provisions while holding an alternative source available. -/
namespace Talmud.ProvisionFromAnotherTown
open Catalog

def words : List String := ["מַה", "טַַעַם", "דְּרִבִּי", "יוּדָה", "מִפְּנֵי", "חַיֵּיהֶן", "שֶׁל", "בְּנֵי", "הָעִיר.", "מַה", "טַעֲמֵיהוֹן", "דְּרַבָּנִין", "מְצוּיִין", "הֵן", "לְהִתְפָּרְנֵס", "מֵעִיר", "אַחֶרֶת."]

abbrev dependent (localNeeded elsewhere : Bool) := localNeeded && !elsewhere

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 2 = ["דְּרִבִּי", "יוּדָה"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 9 = ["מַה", "טַַעַם", "דְּרִבִּי", "יוּדָה", "מִפְּנֵי", "חַיֵּיהֶן", "שֶׁל", "בְּנֵי", "הָעִיר."] ∧
     (words.drop 12).take 5 = ["מְצוּיִין", "הֵן", "לְהִתְפָּרְנֵס", "מֵעִיר", "אַחֶרֶת."]) ∧
    (dependent true e = true ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 9).take 8 = ["מַה", "טַעֲמֵיהוֹן", "דְּרַבָּנִין", "מְצוּיִין", "הֵן", "לְהִתְפָּרְנֵס", "מֵעִיר", "אַחֶרֶת."]) ∧
    (dependent n true = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.ProvisionFromAnotherTown

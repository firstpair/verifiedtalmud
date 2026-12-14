import VerifiedTalmud.Catalog
/-! 1:4:4. The first flag marks a blind bride, the second the view Sumakhos reports from Rabbi Meir. Only the opening view, here a false second flag. -/
namespace Talmud.BlindBrideClaim
open Catalog

def words : List String := ["סוּמָה", "וְאַיְילוֹנִית", "יֵשׁ", "לָהֶן", "טַעֲנַת", "בְּתוּלִין.", "סוּמֲכוֹס", "אָמַר", "מִשֵּׁם", "רִבִּי", "מֵאִיר.", "סוּמָה", "אֵין", "לָהּ", "טֵעֲנַת", "בְּתוּלִים.", "וּמַה", "טַעֲמָא", "דְרִבִּי", "מֵאִיר.", "אֲנִי", "אוֹמֵר.", "מָצָא", "וְאִיבֵּד.", "מַה", "טַעֲמָא", "דְרַבָּנִן.", "יְכוֹלָה", "הִיא", "לְתוֹפְשׂוֹ.", "מָה", "עֲבַד", "לָהּ", "רִבִּי", "מֵאִיר.", "יָכוֹל", "הוּא", "לִדְחוֹתָן", "בְּרוֹק."]

abbrev claim (blind meir : Bool) := !(blind && meir)

def inPassage (p : Person) : Bool :=
  if p = «sumkhos» then decide ((words.drop 6).take 1 = ["סוּמֲכוֹס"]) else
  if p = «rabbi-meir» then decide ((words.drop 10).take 1 = ["מֵאִיר."]) else
  false

theorem textualCase (b m : Bool) :
    (inPassage «sumkhos» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 6 = ["סוּמָה", "וְאַיְילוֹנִית", "יֵשׁ", "לָהֶן", "טַעֲנַת", "בְּתוּלִין."]) ∧
    (claim b m = false ↔ b = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> cases m <;> decide

theorem consequence (m : Bool) :
    (inPassage «sumkhos» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 11).take 5 = ["סוּמָה", "אֵין", "לָהּ", "טֵעֲנַת", "בְּתוּלִים."]) ∧
    (claim true m = true ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.BlindBrideClaim

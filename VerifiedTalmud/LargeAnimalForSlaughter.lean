import VerifiedTalmud.Catalog
/-! 1:8:2. Rabbi Bun bar Ḥiyya asks, and a teaching is found that it is. Rabbi Bun bar Ḥiyya is linked to the catalog’s Rabbi Avin bar Ḥiyya. The second flag marks Rabbi Yehuda’s view. -/
namespace Talmud.LargeAnimalForSlaughter
open Catalog

def words : List String := ["הלכה:", "אֵין", "מוֹכְרִין", "לָהֶם", "בִּמְחוּבָּר", "לַקַּרְקַע", "כול׳.", "רִבִּי", "בּוּן", "בַּר", "חִיָיה", "בָעֵי.", "אַף", "בְּהֵמָה", "גַסָּה", "בַמַּחֲלוֹקֶת", "מוֹכֵר", "לוֹ", "עַל", "מְנָת", "לִשְׁחוֹט.", "אַשְׁכַּח", "תַּנֵּי.", "אַף", "בְּהֵמָה", "גַסָּה", "בַמַּחֲלוֹקֶת.", "רִבִּי", "יוּדָה", "אוֹמֵר.", "מוֹכֵר", "לוֹ", "עַל", "מְנָת", "לִשְׁחוֹט."]

abbrev maySell (forSlaughter yehudaView : Bool) := forSlaughter && yehudaView

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abun-b-rebbi-hiyya» then decide ((words.drop 8).take 3 = ["בּוּן", "בַּר", "חִיָיה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 28).take 1 = ["יוּדָה"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rebbi-abun-b-rebbi-hiyya» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 23).take 4 = ["אַף", "בְּהֵמָה", "גַסָּה", "בַמַּחֲלוֹקֶת."]) ∧
    (maySell f true = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (y : Bool) :
    (inPassage «rebbi-abun-b-rebbi-hiyya» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 16).take 5 = ["מוֹכֵר", "לוֹ", "עַל", "מְנָת", "לִשְׁחוֹט."]) ∧
    (maySell true y = true ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.LargeAnimalForSlaughter

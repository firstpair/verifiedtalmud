import VerifiedTalmud.Catalog
/-! 1:1:4. The flags mark a grain that can become maẓẓah or leaven and the dough made of it. He holds that qeramit can, so its dough is obligated. They dispute the result of the test: he says it was found to leaven, the rabbis that it was not. The ruling for its dough follows the finding. -/
namespace Talmud.QeramitAndTheTest
open Catalog

def words : List String := ["תַּנֵּי", "אָמַר", "רִבִּי", "יוֹחָנָן", "בֶּן", "נוּרִי", "קְרָמִית", "חַיֶיבֶת", "בַּחַלָּה.", "רִבִּי", "יוֹחָנָן", "בֶּן", "נוּרִי", "אָמַר", "בָּאָה", "הִיא", "לִידֵי", "מַצָּה", "וְחָמֵץ", "וְרַבָּנִין", "אָמְרִין", "אֵינָהּ", "בָּאָה", "לִידֵי", "מַצָּה", "וְחָמֵץ.", "וְיִבְדְּקוּהָ.", "עַל", "עִיקַּר", "בְּדִיקוּתָהּ", "הֶם", "חוֹלְקִין.", "רִבִּי", "יוֹחָנָן", "בֶּן", "נוּרִי", "אָמַר", "בְּדָקוּהָ", "וּמְצָאוּהָ", "שֶׁהִיא", "בָּאָה", "לִידֵי", "מַצָּה", "וְחָמֵץ.", "וְרַבָּנִין", "אָמְרִין", "בְּדָקוּהָ", "וְלֹא", "מְצָאוּ", "אוֹתוֹ", "שֶׁהִיא", "בָּאָה", "לִידֵי", "מַצָּה", "וְחָמֵץ."]

abbrev obligatedInHallah (canLeaven isDough : Bool) : Bool := canLeaven && isDough

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-nuri» then decide ((words.drop 1).take 6 = ["אָמַר", "רִבִּי", "יוֹחָנָן", "בֶּן", "נוּרִי", "קְרָמִית"]) else
  false

theorem textualCase (c d : Bool) :
    (inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 6).take 3 = ["קְרָמִית", "חַיֶיבֶת", "בַּחַלָּה."] ∧
     (words.drop 14).take 5 = ["בָּאָה", "הִיא", "לִידֵי", "מַצָּה", "וְחָמֵץ"]) ∧
    (obligatedInHallah c d = true ↔ c = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases d <;> decide

theorem consequence (n : Bool) :
    (inPassage «rabbi-yohanan-b-nuri» = true ∧
     (words.drop 27).take 5 = ["עַל", "עִיקַּר", "בְּדִיקוּתָהּ", "הֶם", "חוֹלְקִין."]) ∧
    (obligatedInHallah n true = n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.QeramitAndTheTest

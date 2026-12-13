import VerifiedTalmud.Catalog
/-! 19:1:8. Hillel recalls the teaching after observing the people and names Shemaya and Avtalyon as his sources. In this account the person whose recollection changes cannot be either named teacher. Once one of the two named teachers is fixed, exactly one distinct teacher remains as the other source of the recollection. -/
namespace Talmud.HillelAndTheReturnOfAMemory
open Catalog

def words : List String := ["שָׁאֲלוּ", "לְהִלֵּל", "הַזָּקֵן.", "מַה", "לַעֲשׂוֹת", "לָעָם", "שֶׁלֹּא", "הֵבִיאוּ", "סַכִּינֵיהֶן", "עִמָּהֶם.", "אָמַר", "לָהֶן.", "הֲלָכָה", "שָׁמַעְתִּי", "וְשָׁכַחְתִּי.", "אֶלָּא", "הַנִּיחוּ", "לָהֶן", "לְיִשְׂרָאֵל.", "אִם", "אֵינָן", "נְבִיאִים", "בְּנֵי", "נְבִיאִים", "הֵן.", "מִיָּד", "כָּל", "מִי", "שֶׁהָיָה", "פִּסָחוּ", "טְלֶה", "הָיָה", "תוֹחְבָהּ", "בְּגִיזָתָהּ.", "גְּדִי", "הָיָה", "קוֹשְׁרוֹ", "בְקַרְנָיו.", "וְנִמְצְאוּ", "פִּסָחֵיהֶן", "מְבִיאִין", "סַכִּינֵיהֶן", "עִמָּהֶן.", "כֵּיוָן", "שֶׁרָאָה", "מַעֲשֶׂה", "נִזְכַּר", "הֲלָכָה.", "אָמַר", "לָהֶן.", "כָּךְ", "שָׁמַעְתִּי", "מִפִּי", "שְׁמַעְיָה", "וְאַבָטַלְיוֹן."]

def teacher (p : Person) := p = «shemaya-the-teacher» ∨ p = «avtalyon»
def recalled (p : Person) (observed : Bool) := p = «hillel» ∧ observed = true

def inPassage (p : Person) : Bool :=
  if p = «hillel» then decide ((words.drop 1).take 2 = ["לְהִלֵּל", "הַזָּקֵן."]) else
  if p = «shemaya-the-teacher» then decide ((words.drop 53).take 1 = ["שְׁמַעְיָה"]) else
  if p = «avtalyon» then decide ((words.drop 54).take 1 = ["וְאַבָטַלְיוֹן."]) else
  false

theorem textualCase (p q : Person) (t : Bool) :
    (inPassage «hillel» = true ∧
     inPassage «shemaya-the-teacher» = true ∧
     inPassage «avtalyon» = true ∧
     (words.drop 12).take 3 = ["הֲלָכָה", "שָׁמַעְתִּי", "וְשָׁכַחְתִּי."] ∧
     (words.drop 43).take 5 = ["כֵּיוָן", "שֶׁרָאָה", "מַעֲשֶׂה", "נִזְכַּר", "הֲלָכָה."] ∧
     (words.drop 50).take 5 = ["כָּךְ", "שָׁמַעְתִּי", "מִפִּי", "שְׁמַעְיָה", "וְאַבָטַלְיוֹן."]) ∧
    (recalled p t → teacher q → p ≠ q) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨rfl,_⟩ (rfl|rfl) <;> decide

theorem consequence (p : Person) :
    (inPassage «hillel» = true ∧
     inPassage «shemaya-the-teacher» = true ∧
     inPassage «avtalyon» = true ∧
     (words.drop 15).take 4 = ["אֶלָּא", "הַנִּיחוּ", "לָהֶן", "לְיִשְׂרָאֵל."] ∧
     (words.drop 43).take 5 = ["כֵּיוָן", "שֶׁרָאָה", "מַעֲשֶׂה", "נִזְכַּר", "הֲלָכָה."] ∧
     (words.drop 52).take 3 = ["מִפִּי", "שְׁמַעְיָה", "וְאַבָטַלְיוֹן."]) ∧
    (teacher p → ∃ q, teacher q ∧ q ≠ p ∧ ∀ r, teacher r → r ≠ p → r = q) := by
  refine ⟨by decide, ?_⟩
  have h : «shemaya-the-teacher» ≠ «avtalyon» := by decide
  unfold teacher
  rintro (rfl|rfl)
  · refine ⟨«avtalyon»,?_⟩; grind
  · refine ⟨«shemaya-the-teacher»,?_⟩; grind

end Talmud.HillelAndTheReturnOfAMemory

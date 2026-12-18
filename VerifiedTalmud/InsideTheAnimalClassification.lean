import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 8:1:16. Model the contrast between the ruling reported from Rabbi Yoḥanan and Rabbi Yona’s objection with two features of what was found inside. Only a beast of a forbidden kind separates the two tests. In Rabbi Yona’s reading the first classification excludes a bird and the second excludes a forbidden kind even among beasts. The latter condition cannot replace the former. -/
namespace Talmud.InsideTheAnimalClassification
open Catalog

def words : List String := ["אַבָּא", "בַּר", "רַב", "הוּנָא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "הַשּׁוֹחֵט", "בְּהֵמָה", "וּמָצָא", "בָהּ", "חֲזִיר", "מוּתָּר", "בַּאֲכִילָה.", "רִבִּי", "יוֹנָה", "אָמַר", "אָסוּר", "בַּאֲכִילָה.", "מַה", "טַעֲמָא", "בְּהֵמָה", "בַּבְּהֵמָה", "תֹאכֵלוּ.", "וְלֹא", "עוֹף", "בַּבְּהֵמָה", "תֹאכֵלוּ.", "וְלֹא", "שֶׁקֶץ", "בָּאֲכִילָה."]

def qualifies (strict beast forbiddenKind : Bool) := beast && !(strict && forbiddenKind)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 5).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-yonah» then decide ((words.drop 14).take 2 = ["רִבִּי", "יוֹנָה"]) else
  false


def participant (p : Person) : Bool :=
  if p = «abba-b-rab-huna» then decide ((words.drop 0).take 4 = ["אַבָּא", "בַּר", "רַב", "הוּנָא"]) else
  false

theorem textualCase (b f : Bool) :
    (participant «abba-b-rab-huna» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yonah» = true ∧
     (words.drop 7).take 7 = ["הַשּׁוֹחֵט", "בְּהֵמָה", "וּמָצָא", "בָהּ", "חֲזִיר", "מוּתָּר", "בַּאֲכִילָה."] ∧
     (words.drop 14).take 5 = ["רִבִּי", "יוֹנָה", "אָמַר", "אָסוּר", "בַּאֲכִילָה."]) ∧
    (qualifies false b f ≠ qualifies true b f ↔ b = true ∧ f = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases b <;> cases f <;> decide

theorem consequence (b f : Bool) :
    (participant «abba-b-rab-huna» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yonah» = true ∧
     (words.drop 21).take 7 = ["בְּהֵמָה", "בַּבְּהֵמָה", "תֹאכֵלוּ.", "וְלֹא", "עוֹף", "בַּבְּהֵמָה", "תֹאכֵלוּ."] ∧
     (words.drop 28).take 3 = ["וְלֹא", "שֶׁקֶץ", "בָּאֲכִילָה."]) ∧
    (qualifies true false f = false ∧ qualifies true b true = false ∧ qualifies true true false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases b <;> cases f <;> decide

end Talmud.InsideTheAnimalClassification

import VerifiedTalmud.Catalog
/-! 3:8:5–6. The flag marks a person whose exposure is a great disgrace, which the paragraph says of a woman. Rabbi Yose is taken as the Jerusalem amora before whom Rabbi Ḥaggai asks. The next rule again applies to the man and not to the woman. The model reuses the same flag for both rules. -/
namespace Talmud.StonedUnclothedDifference
open Catalog

def paragraph5 : List String := ["הָאִישׁ", "נִסְקָל", "עָרוֹם", "וְאֵין", "הָאִשָּׁה", "נִסְקֶלֶת", "עֲרוּמָּה.", "דִּכְתִיב", "וּסְקַלְתָּם", "אוֹתוֹ.", "לֹא", "אֶת", "כְּסוּתוֹ.", "רִבִּי", "חַגַּי", "בְּעֵי", "קוֹמֵי", "רִבִּי", "יוֹסֵי.", "וְהָכְתִיב", "וּסְקַלְתֶּם", "אוֹתָם", "בָּאֲבָנִים.", "מֵעַתָּה", "אוֹתָם.", "לֹא", "אֶת", "כְּסוּתָם.", "מַאי", "כְדוֹן.", "אִישׁ", "עַל", "יְדֵי", "שֶׁאֵין", "נִיווּלוֹ", "מְרוּבֶּה.", "לְפִיכָךְ", "נִסְקָל", "עָרוֹם.", "אֲבָל", "אִשָּׁה", "עַל", "יְדֵי", "שֶׁנִּיווּלָהּ", "מְרוּבֶּה.", "לְפִיכָךְ", "אֵינָהּ", "נִסְקֶלֶת", "עֲרוּמָּה."]
def paragraph6 : List String := ["הָאִישׁ", "נִתְלֶה", "וְאֵין", "הָאִשָּׁה", "נִתְלֵית.", "דִּכְתִיב", "וְתָלוּ", "אוֹתוֹ.", "וְלֹא", "אוֹתָהּ."]

def words : List String := paragraph5 ++ paragraph6
abbrev stonedNaked (greatDisgrace : Bool) := !greatDisgrace
abbrev hanged (greatDisgrace : Bool) := !greatDisgrace

def inPassage (p : Person) : Bool :=
  if p = «rabbi-haggai» then decide ((words.drop 14).take 1 = ["חַגַּי"]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 18).take 1 = ["יוֹסֵי."]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-haggai» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 39).take 6 = ["אֲבָל", "אִשָּׁה", "עַל", "יְדֵי", "שֶׁנִּיווּלָהּ", "מְרוּבֶּה."]) ∧
    (stonedNaked g = false ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-haggai» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 49).take 5 = ["הָאִישׁ", "נִתְלֶה", "וְאֵין", "הָאִשָּׁה", "נִתְלֵית."]) ∧
    (hanged g = stonedNaked g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.StonedUnclothedDifference

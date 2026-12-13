import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 8:2:5. The flask passes to Zosimos and the subsequent question goes to Rabbi Yirmeya. These two roles cannot be exchanged while preserving the three identifications. Model one continuous bathhouse visit from entry through the time just before departure. For an application preceding departure, being outside that visit is equivalent to applying the sabbatical oil before entry. -/
namespace Talmud.ZosimosAndTheBathhouse
open Catalog

def words : List String := ["קַל", "מֵהֶן", "שְׁבִיעִית", "שֶׁנִּיתְּנָה", "לְהַדְלָקַת", "הַנֵּר.", "וּתְרוּמָה", "לֹא", "נִתְּנָה", "לְהַדְלָקַת", "הַנֵּר.", "תְּרוּמָה", "טְמֵיאָה", "נִיתְּנָה", "לְהַדְלָקַת", "הַנֵּר.", "שְׁבִיעִית", "אֲפִילוּ", "טְהוֹרָה", "נִיתְּנָה", "לְהַדְלָקַת", "הַנֵּר.", "רִבִּי", "חִזְקִיָּה", "עָל", "מִסְחֵי", "יְהַב", "צְלוּחִיתָא", "לְזוֹסִימִי", "אוֹרִיָּירָא.", "אָמַר", "לֵיהּ", "אַעִיל", "לָהּ", "לִי", "לָאֲשׁוּנָא.", "אָמַר", "לֵיהּ", "לֵית", "אָסוּר.", "אָתָא", "שָׁאַל", "לְרִבִּי", "יִרְמְיָה.", "אָמַר", "לֵיהּ", "אָתָא", "וְאָמַר", "לֵיהּ", "לִמַּדְתָּנוּ", "וְתַנֵּי", "כֵן", "אֵין", "סָכִין", "שֶׁמֶן", "שֶׁל", "שְׁבִיעִית", "בַּמֶּרְחָץ", "אֲבָל", "סָךְ", "הוּא", "מִבְּחוּץ", "וְנִכְנַס."]

def episode (bather attendant consulted : Person) :=
  bather = «rabbi-hizkiyah» ∧ attendant = «zosimos-the-bath-attendant» ∧ consulted = «rabbi-yirmeyah»
def outside (applyAt enter leave : Nat) := applyAt < enter ∨ leave ≤ applyAt

def inPassage (p : Person) : Bool :=
  if p = «rabbi-hizkiyah» then decide ((words.drop 22).take 2 = ["רִבִּי", "חִזְקִיָּה"]) else
  if p = «zosimos-the-bath-attendant» then decide ((words.drop 28).take 2 = ["לְזוֹסִימִי", "אוֹרִיָּירָא."]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 42).take 2 = ["לְרִבִּי", "יִרְמְיָה."]) else
  false

theorem textualCase (p q r : Person) :
    (inPassage «rabbi-hizkiyah» = true ∧
     inPassage «zosimos-the-bath-attendant» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 26).take 4 = ["יְהַב", "צְלוּחִיתָא", "לְזוֹסִימִי", "אוֹרִיָּירָא."] ∧
     (words.drop 40).take 4 = ["אָתָא", "שָׁאַל", "לְרִבִּי", "יִרְמְיָה."]) ∧
    (episode p q r → p = «rabbi-hizkiyah» ∧ q = «zosimos-the-bath-attendant» ∧ r = «rabbi-yirmeyah» ∧ ¬ episode p r q) := by
  refine ⟨by decide, ?_⟩
  rintro ⟨rfl,rfl,rfl⟩
  exact ⟨rfl,rfl,rfl,fun h => (by decide : «rabbi-yirmeyah» ≠ «zosimos-the-bath-attendant») h.2.1⟩

theorem consequence (a entry departure : Nat) :
    (inPassage «rabbi-hizkiyah» = true ∧
     inPassage «zosimos-the-bath-attendant» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 52).take 11 = ["אֵין", "סָכִין", "שֶׁמֶן", "שֶׁל", "שְׁבִיעִית", "בַּמֶּרְחָץ", "אֲבָל", "סָךְ", "הוּא", "מִבְּחוּץ", "וְנִכְנַס."]) ∧
    (entry < departure → a < departure → (outside a entry departure ↔ a < entry)) := by
  refine ⟨by decide, ?_⟩
  unfold outside
  omega

end Talmud.ZosimosAndTheBathhouse

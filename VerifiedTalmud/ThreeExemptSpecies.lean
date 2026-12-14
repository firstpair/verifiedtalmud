import VerifiedTalmud.Catalog
/-! 1:1:6. Count each named species once. A true flag selects the view of Rabbi Ba bar Mamal and a false one the view Rabbi Hila reports. -/
namespace Talmud.ThreeExemptSpecies
open Catalog

def words : List String := ["תַּנֵּי", "בְּשֵׁם", "רִבִּי", "שִׁמְעוֹן", "אֵין", "לָךְ", "בָּא", "לְמַחֲשֶׁבֶת", "פְּטוֹר", "אֶלָּא", "שְׁלֹשֶׁת", "הַמִּינִין", "בִּלְבַד", "רִימוֹן", "וְשִׁקְמִים", "וּצְלָף.", "מַהוּ", "שֶׁיְּהוּ", "חַיָיבִין", "בְּמַעֲשֵׂר.", "תַּפְלוּגְתָא", "דְּרִבִּי", "בָּא", "בַּר", "מָמָל", "וּדְרִבִּי", "הִילָא.", "דְּאִיתפַלְּגוֹן", "הַמְּשַׁמֵּר", "פֵּירוֹתָיו", "לָעֵצִים", "רִבִּי", "בָּא", "בַּר", "מָמָל", "אָמַר", "חַיָיב.", "רִבִּי", "הִילָא", "בְשֵׁם", "רִבִּי", "יוֹסֵי", "אָמַר", "פָּטוּר.", "רִבִּי", "בָּא", "בַּר", "מָמָל", "אָמַר", "חַיָיב.", "מִן", "הָדָא", "וּבָא", "הַלֵּוִי", "כִּי", "אֵין", "לוֹ", "חֶלֶק", "וְנַחֲלָה", "עִמָּךְ.", "מִמָּה", "שֶׁיֵּשׁ", "לָךְ", "וְאֵין", "לוֹ", "אַתְּ", "חַיָיב", "לִיתֵּן", "לוֹ.", "יָצָא", "הֶבְקֵר", "שֶׁיָּדָךְ", "וְיָדוֹ", "שָׁוִין", "בּוֹ.", "הוּא", "לֶקֶט", "הִיא", "שִׁכְחָה", "הִיא", "פֵיאָה", "הִיא", "הֶבְקֵר."]

abbrev liable (mamalView : Bool) := mamalView

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 4 = ["תַּנֵּי", "בְּשֵׁם", "רִבִּי", "שִׁמְעוֹן"]) else
  if p = «rebbi-abba-b-rebbi-mamal» then decide ((words.drop 22).take 3 = ["בָּא", "בַּר", "מָמָל"]) else
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 38).take 1 = ["הִילָא"]) else
  false

theorem textualCase (r s c : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 10).take 6 = ["שְׁלֹשֶׁת", "הַמִּינִין", "בִּלְבַד", "רִימוֹן", "וְשִׁקְמִים", "וּצְלָף."]) ∧
    (r = 1 → s = 1 → c = 1 → r + s + c = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 31).take 6 = ["רִבִּי", "בָּא", "בַּר", "מָמָל", "אָמַר", "חַיָיב."] ∧
     (words.drop 42).take 2 = ["אָמַר", "פָּטוּר."]) ∧
    (liable a ≠ liable b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ThreeExemptSpecies

import VerifiedTalmud.Catalog
/-! 1:1:8. In Rabbi Zeira’s account of Shmuel’s position, the individual can complete a majority. With a fixed population this happens exactly when the earlier count equals half the population rounded down. The question following Rabbi Yoḥanan’s view concerns two offerings. In the reply, a strict majority and a strict minority cannot both hold, and outside a tie precisely one of them holds. The tie is not decided here. -/
namespace Talmud.OnePersonCompletesTheMajority
open Catalog

def words : List String := ["חֲבֵרַיָיא", "בְשֵׁם", "שְׁמוּאֵל.", "יָחִיד", "מַשְׁלִים", "לְרוֹב", "הַצִּיבּוּר", "הִיא", "מַתְנִיתָא.", "אֲבָל", "כָּל", "יָחִיד", "וְיָחִיד", "שֶׁעָשָׂה", "בִפְנֵי", "עַצְמוֹ", "פָּטוּר.", "אָמַר", "רִבִּי", "יוֹחָנָן", "אֲפִילוּ", "כָּל", "יָחִיד", "וְיָחִיד", "שֶׁעָשָׂה", "בִפְנֵי", "עַצְמוֹ", "מֵבִיא", "כִשְׂבָּה", "וּשְׂעִירָה.", "וְקַשְׁיָא", "עַל", "דַּעְתֵּיהּ", "דִּשְׁמוּאֵל", "לֹא", "נִמְצָא", "כָּל", "יָחִיד", "וְיָחִיד", "מִתְכַּפֵּר", "לוֹ", "בִשְׁנֵי", "חַטָּאוֹת.", "רִבִּי", "זְעִירָא", "בְשֵׁם", "שְׁמוּאֵל.", "הַיָּחִיד", "תָלוּי.", "אָכְלוּ", "רוֹב.", "בֵּית", "דִּין", "מְבִיאִין.", "אָכְלוּ", "מִיעוּט.", "הַיָּחִיד", "מֵבִיא.", "כָּל", "הַהוֹרָיָיה", "שֶׁבֵּית", "דִּין", "פָּר", "אֵין", "הַיָּחִיד", "מֵבִיא", "כִשְׂבָּה", "וּשְׂעִירָה."]

def majority (participants population : Nat) := population < 2*participants

def inPassage (p : Person) : Bool :=
  if p = «shmuel-(amora)» then decide ((words.drop 1).take 2 = ["בְשֵׁם", "שְׁמוּאֵל."]) else
  if p = «rav-zera» then decide ((words.drop 43).take 2 = ["רִבִּי", "זְעִירָא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 18).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  false

theorem textualCase (n p : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 3).take 6 = ["יָחִיד", "מַשְׁלִים", "לְרוֹב", "הַצִּיבּוּר", "הִיא", "מַתְנִיתָא."] ∧
     (words.drop 49).take 5 = ["אָכְלוּ", "רוֹב.", "בֵּית", "דִּין", "מְבִיאִין."]) ∧
    ((¬ majority n p ∧ majority (n+1) p) ↔ n = p/2) := by
  refine ⟨by decide, ?_⟩
  unfold majority
  omega

theorem consequence (n p : Nat) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 34).take 9 = ["לֹא", "נִמְצָא", "כָּל", "יָחִיד", "וְיָחִיד", "מִתְכַּפֵּר", "לוֹ", "בִשְׁנֵי", "חַטָּאוֹת."] ∧
     (words.drop 47).take 11 = ["הַיָּחִיד", "תָלוּי.", "אָכְלוּ", "רוֹב.", "בֵּית", "דִּין", "מְבִיאִין.", "אָכְלוּ", "מִיעוּט.", "הַיָּחִיד", "מֵבִיא."]) ∧
    (p ≠ 2*n → (majority n p ↔ ¬ 2*n < p)) := by
  refine ⟨by decide, ?_⟩
  unfold majority
  omega

end Talmud.OnePersonCompletesTheMajority

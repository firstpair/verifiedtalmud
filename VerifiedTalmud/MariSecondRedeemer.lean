import VerifiedTalmud.Catalog
/-! 1:2:11. Use only the two separate groups described after Abba Mari’s correction. The premise excludes both overlap and unrelated claimants. The model does not decide the case of a relative of both parties. Under the exclusive alternatives the two answers always differ. -/
namespace Talmud.MariSecondRedeemer
open Catalog

def words : List String := ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "כְּדִבְרֵי", "מִי", "שֶׁהוּא", "אוֹמֵר", "לְשִׁיעְבּוּד", "מַשְׁלִם", "וְיוֹצֵא.", "וְהָתַנֵּי.", "אִם", "מִשֶּׁגְּאָלוֹ", "הֲרֵי", "כְנִמְכַּר", "לוֹ", "מְשַׁעְבֵּד", "וְיוֹצֵא.", "אָמַר", "רִבִּי", "אַבָּא", "מָרִי.", "לֵית", "כָּאן", "מְשַׁעְבֵּד", "וְיוֹצֵא", "אֶלָּא", "מַשְׁלִים", "וְיוֹצֵא.", "רָצוּ", "קְרוֹבָיו", "שֶׁלָּרִאשׁוֹן", "לִיגָּאֵל", "גּוֹאֲלִין", "לָהֶן.", "רָצוּ", "קְרוֹבָיו", "שֶׁלַּשֵּׁינִי", "לִיגָּאֵל", "אֵין", "גּוֹאֲלִים", "לָהֶם.", "רִבִּי", "יָסָא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "אַתְיָיא", "כְּמָאן", "דְּאָמַר.", "בְּאֵלֶּה", "לְשִׁחְרוּר", "וּבִשְׁאַר", "כָּל", "אָדָם", "לְשִׁיעְבּוּד."]

abbrev mayRedeem (first second : Bool) := first = true ∧ second = false

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-mari» then decide ((words.drop 24).take 1 = ["אַבָּא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 1 = ["יוֹחָנָן."]) else
  false

theorem textualCase (first second : Bool) :
    (inPassage «rebbi-abba-mari» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 33).take 6 = ["רָצוּ", "קְרוֹבָיו", "שֶׁלָּרִאשׁוֹן", "לִיגָּאֵל", "גּוֹאֲלִין", "לָהֶן."] ∧
     (words.drop 39).take 7 = ["רָצוּ", "קְרוֹבָיו", "שֶׁלַּשֵּׁינִי", "לִיגָּאֵל", "אֵין", "גּוֹאֲלִים", "לָהֶם."]) ∧
    (first ≠ second → (mayRedeem first second ↔ second = false)) := by
  refine ⟨by decide, ?_⟩
  cases first <;> cases second <;> decide

theorem consequence (first second : Bool) :
    (inPassage «rebbi-abba-mari» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 26).take 7 = ["לֵית", "כָּאן", "מְשַׁעְבֵּד", "וְיוֹצֵא", "אֶלָּא", "מַשְׁלִים", "וְיוֹצֵא."] ∧
     (words.drop 33).take 3 = ["רָצוּ", "קְרוֹבָיו", "שֶׁלָּרִאשׁוֹן"]) ∧
    (first ≠ second → (mayRedeem first second ↔ ¬ mayRedeem second first)) := by
  refine ⟨by decide, ?_⟩
  cases first <;> cases second <;> decide

end Talmud.MariSecondRedeemer

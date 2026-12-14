import VerifiedTalmud.Catalog
/-! 6:5:1–2. The flags mark a priest, Rebbi Jehudah’s view, and a man who already has a wife and children. The anonymous Mishnah allows it only to one who has them; Rebbi Jehudah forbids the priest even then. The Halakhah answers that he too is forbidden, since he has yet to fulfil the commandment to have children. -/
namespace Talmud.SterileWomanAndThePriest
open Catalog

def paragraph1 : List String := ["משנה:", "כֹּהֵן", "הֶדְיוֹט", "לֹא", "יִשָּׂא", "אֶת", "אַיְילוֹנִית", "אֶלָּא", "אִם", "כֵּן", "יֵשׁ", "לוֹ", "אִשָּׁה", "וּבָנִים.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "אַף", "מִי", "שֶׁיֵּשׁ", "לוֹ", "אִשָּׁה", "וּבָנִים", "לֹא", "יִשָּׂא", "אֶת", "אַיְילוֹנִית", "שֶׁהִיא", "זוֹנָה", "הָאֲמוּרָה", "בַתּוֹרָה.", "וַחֲכָמִים", "אוֹמְרִים", "אֵין", "זוֹנָה", "אֶלָּא", "גִיּוֹרֶת", "וּמְשׁוּחֲרֶרֶת", "וְשֵׁנִּבְעֲלָה", "בְּעִילַת", "זְנוּת."]
def paragraph2 : List String := ["הלכה:", "כֹּהֵן", "הֶדְיוֹט", "לֹא", "יִשָּׂא", "אֶת", "אַיְילוֹנִית", "כול׳.", "הָא", "יִשְׂרָאֵל", "שֶׁאֵין", "לוֹ", "אִשָּׁה", "וּבָנִים", "מוּתָּר", "בָּהּ.", "עוֹד", "הוּא", "אָסוּר", "בָּהּ.", "אֶלָּא", "בְגִין", "דְּתַנִּינָן", "תַּמָּן", "אֵין", "זוֹנָה", "הָאֲמוּרָה", "בַתּוֹרָה", "אֶלָּא", "גִיּוֹרֶת", "וּמְשׁוּחֲרֶרֶת", "וְשֶׁנִּבְעֲלָה", "בְּעִילַת", "זְנוּת.", "וְכוּלְּהוֹן", "לַכֹּהֵן.", "לְפוּם", "כֵּן", "לֹא", "תַנִּינָהּ."]

def words : List String := paragraph1 ++ paragraph2
abbrev mayMarry (priest yehudaView hasWifeAndChildren : Bool) := hasWifeAndChildren && !(priest && yehudaView)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 14).take 2 = ["רִבִּי", "יְהוּדָה"]) else
  false

theorem textualCase (h p y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 7).take 7 = ["אֶלָּא", "אִם", "כֵּן", "יֵשׁ", "לוֹ", "אִשָּׁה", "וּבָנִים."]) ∧
    (mayMarry true true h = false ∧ mayMarry true false true = true ∧ mayMarry p y false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases p <;> cases y <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 57).take 4 = ["עוֹד", "הוּא", "אָסוּר", "בָּהּ."]) ∧
    (mayMarry false y false = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.SterileWomanAndThePriest

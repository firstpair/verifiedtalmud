import VerifiedTalmud.Catalog
/-! 2:4:2. The first flag says the writing is holy; the second that it was written in order to be erased. A scroll given for erasure is treated as not defiling. Books defile the hands only because of their holiness; a book not given for erasure defiles exactly when it is holy. -/
namespace Talmud.SotahScrollAndTheHands
open Catalog

def words : List String := ["הלכה:", "רִבִּי", "יוֹסֵי", "אוֹמֵר", "לֹא", "הָיָה", "מַפְסִיק", "כול׳.", "לֵוִי", "בַּר", "סִיסִי", "בְּעָא", "קוֹמֵי", "רִבִּי.", "מְגִילַּת", "סוֹטָה", "מָהוּ", "שֶׁתְּטַמֵּא", "אֶת", "הַיָּדַיִם.", "אָמַר", "לֵיהּ.", "הֲרֵי", "זֶה", "שְׁאֵלָה.", "אָמַר", "רִבִּי", "יוֹסֵי.", "אֵינָהּ", "שְׁאֵילָה.", "כְּלוּם", "גָּזְרוּ", "עַל", "הַסְּפָרִים", "שֶׁיְּטַמְּאוּ", "אֶת", "הַיָּדַיִם", "לֹא", "מִפְּנֵי", "קְדוּשָׁתָן.", "וְזוֹ", "לִמְחִיקָה", "נִיתְּנָה.", "לֹא", "צוֹרְכָא", "דְלֹא", "הוֹאִיל", "וְנִיתְּנָה", "לִמְחִיקָה."]

abbrev defilesHands (holy givenForErasure : Bool) : Bool := holy && !givenForErasure

def inPassage (p : Person) : Bool :=
  if p = «levi-b-sisi» then decide ((words.drop 8).take 4 = ["לֵוִי", "בַּר", "סִיסִי", "בְּעָא"]) else
  if p = «rabi» then decide ((words.drop 12).take 2 = ["קוֹמֵי", "רִבִּי."]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 14).take 6 = ["מְגִילַּת", "סוֹטָה", "מָהוּ", "שֶׁתְּטַמֵּא", "אֶת", "הַיָּדַיִם."]) ∧
    (defilesHands h true = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «levi-b-sisi» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 30).take 10 = ["כְּלוּם", "גָּזְרוּ", "עַל", "הַסְּפָרִים", "שֶׁיְּטַמְּאוּ", "אֶת", "הַיָּדַיִם", "לֹא", "מִפְּנֵי", "קְדוּשָׁתָן."]) ∧
    (defilesHands h false = h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.SotahScrollAndTheHands

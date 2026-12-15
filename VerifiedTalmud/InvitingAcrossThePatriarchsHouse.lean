import VerifiedTalmud.Catalog
/-! 7:5:4. If they usually pass from one group to the other, they invite together, otherwise not; the flags mark two rooms and passing between them. He placed his speaker in the middle doorway of the study house and invited for both groups, so that they counted as joined. -/
namespace Talmud.InvitingAcrossThePatriarchsHouse
open Catalog

def words : List String := ["אִילֵּין", "בֵּית", "נְשִׂאֵי", "מַה", "אַתְּ", "עֲבַד", "לוֹן", "בְּבַיִת", "אֶחָד", "אוּ", "בִשְׁנֵי", "בָּתִּים.", "נֹאמַר", "אִם", "הָיָה", "דַּרְכָּן", "לַעֲבוֹר", "אֵילּוּ", "עַל", "אֵילּוּ", "מְזַמְּנִין.", "וְאִם", "לָאו", "אֵין", "מְזַמְּנִין.", "רִבִּי", "בֶּרֶכְיָה", "מוֹקִים", "לַאֲמוֹרֵיהּ", "עַל", "תַּרְעָא", "מְצִיעְיָא", "דְּבֵי", "מִדְרָשָּׁא", "וְהוּא", "מְזַמֵּן", "עַל", "אִילֵּין", "וְעַל", "אִילֵּין."]

abbrev joinForZimmun (twoRooms passBetween : Bool) : Bool := !twoRooms || passBetween

def inPassage (p : Person) : Bool :=
  if p = «rabbi-berekhyah» then decide ((words.drop 25).take 2 = ["רִבִּי", "בֶּרֶכְיָה"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-berekhyah» = true ∧
     (words.drop 13).take 7 = ["אִם", "הָיָה", "דַּרְכָּן", "לַעֲבוֹר", "אֵילּוּ", "עַל", "אֵילּוּ"]) ∧
    (joinForZimmun true true = true ∧ joinForZimmun true false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (t p : Bool) :
    (inPassage «rabbi-berekhyah» = true ∧
     (words.drop 34).take 5 = ["וְהוּא", "מְזַמֵּן", "עַל", "אִילֵּין", "וְעַל"]) ∧
    (joinForZimmun t true = true ∧ joinForZimmun false p = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases p <;> decide

end Talmud.InvitingAcrossThePatriarchsHouse

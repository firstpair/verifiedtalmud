import VerifiedTalmud.Catalog
/-! 19:3:1. The first flag marks sprinkling by hand, the second use of a vessel. One sprinkles by hand but not from a vessel. Count the days since the circumcision and mark his view. He lets the baby be bathed on the third day when it falls on the Sabbath, citing “on the third day when they were hurting”. Rebbi Jehudah’s ruling on the hermaphrodite is not modeled. -/
namespace Talmud.BathingOnTheThirdDay
open Catalog

def words : List String := ["משנה:", "מַרְחִיצִין", "אֶת", "הַקָּטָן", "לִפְנֵי", "הַמִּילָה", "וּלְאַחַר", "הַמִּילָה", "וּמְזַלְּפִין", "עָלָיו", "בַּיָּד", "אֲבָל", "לֹא", "בְכֶּלִי.", "רִבִּי", "אֶלְעָזָר", "בֶּן", "עֲזַרְיָה", "אוֹמֵר", "מַרְחִיצִין", "אֶת", "הַקָּטָן", "בַּיּוֹם", "הַשְּׁלִישִׁי", "שֶׁחָל", "לִהְיוֹת", "בַּשַּׁבָּת", "שֶׁנֶּאֱמַר", "וַיְהִי", "בַיּוֹם", "הַשְּׁלִישִׁי", "בִּהְיוֹתָם", "כֹּאֲבִים.", "סָפֵק", "וְאַנְדְּרוֹגִינֹס", "אֵין", "מְחַלְּלִין", "עָלָיו", "אֶת", "הַשַּׁבָּת", "רִבִּי", "יְהוּדָה", "מַתִּיר", "בָּאַנְדְּרוֹגִינֹס:"]

abbrev sprinkleAllowed (byHand vessel : Bool) := byHand && !vessel
abbrev mayBathe (day : Nat) (eleazarView : Bool) : Bool := eleazarView && day == 3

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-azaryah» then decide ((words.drop 14).take 4 = ["רִבִּי", "אֶלְעָזָר", "בֶּן", "עֲזַרְיָה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 40).take 3 = ["רִבִּי", "יְהוּדָה", "מַתִּיר"]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 8).take 6 = ["וּמְזַלְּפִין", "עָלָיו", "בַּיָּד", "אֲבָל", "לֹא", "בְכֶּלִי."]) ∧
    (sprinkleAllowed true false = true ∧ sprinkleAllowed h true = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-azaryah» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 19).take 8 = ["מַרְחִיצִין", "אֶת", "הַקָּטָן", "בַּיּוֹם", "הַשְּׁלִישִׁי", "שֶׁחָל", "לִהְיוֹת", "בַּשַּׁבָּת"]) ∧
    (mayBathe 3 true = true ∧ mayBathe 3 false = false ∧ mayBathe 2 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BathingOnTheThirdDay

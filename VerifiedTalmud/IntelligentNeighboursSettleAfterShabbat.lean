import VerifiedTalmud.Catalog
/-! 16:4:3–4. The first flag marks Shabbat, the second a fire. It is the way to invite guests on Shabbat, so he may invite them to save food. The first flag marks intelligent rescuers, the second a pledge left with him. Because there is no pledge, the mishna says “if they are intelligent”: they settle later. The text spells the name אבא מארי; the catalog has אבא מרי. -/
namespace Talmud.IntelligentNeighboursSettleAfterShabbat
open Catalog

def paragraph3 : List String := ["וְאוֹמֵר", "לַאֲחֵרִים", "בּוֹאוּ", "וְהַצִּילוּ", "לָכֶם.", "שֶׁכֵּן", "דַּרְכָּן", "לְהַזְמִין", "אוֹרְחִין", "בַּשַּׁבָּת."]
def paragraph4 : List String := ["אִם", "הָיוּ", "פִקְחִין", "עוֹשִׂין", "עִמּוֹ", "חֶשְׁבּוֹן", "לְאַחַר", "הַשַּׁבָּת.", "תַּמָּן", "תַּנִּינָן.", "מַנִּיחַ", "טַלִּיתוֹ", "אֶצְלוֹ", "וְעוֹשֶׂה", "עִמּוֹ", "חֶשְׁבּוֹן", "לְאַחַר", "שַׁבָּת.", "תַּמָּן", "אַתָּ", "אָמַר.", "מַשְׁכּוֹנֵיהּ", "גַּבֵּיהּ.", "הָכָא", "מַאי", "אִית", "לָךְ.", "אָמַר", "רִבִּי", "אַבָּא", "מָארִי.", "לְכָךְ", "שָׁנִינוּ.", "נִקְרָא", "פִיקֵּחַ."]

def words : List String := paragraph3 ++ paragraph4
abbrev settleLater (intelligent hasPledge : Bool) : Bool := intelligent || hasPledge
abbrev mayInvite (shabbat fire : Bool) : Bool := fire

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-mari» then decide ((words.drop 37).take 4 = ["אָמַר", "רִבִּי", "אַבָּא", "מָארִי."]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rebbi-abba-mari» = true ∧
     (words.drop 5).take 5 = ["שֶׁכֵּן", "דַּרְכָּן", "לְהַזְמִין", "אוֹרְחִין", "בַּשַּׁבָּת."]) ∧
    (mayInvite s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (p : Bool) :
    (inPassage «rebbi-abba-mari» = true ∧
     (words.drop 41).take 4 = ["לְכָךְ", "שָׁנִינוּ.", "נִקְרָא", "פִיקֵּחַ."]) ∧
    (settleLater true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.IntelligentNeighboursSettleAfterShabbat

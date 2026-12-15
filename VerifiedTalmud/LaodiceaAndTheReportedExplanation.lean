import VerifiedTalmud.Catalog
/-! 3:1:8. Record the reported death and the sign in the pipes in narrative order. Separate the speakers’ explanation about devotion to circumcision from the events being explained. -/
namespace Talmud.LaodiceaAndTheReportedExplanation
open Catalog

def words : List String := ["כַּד", "דְּמָךְ", "רִבִּי", "יָסָא", "בַּר", "חַלְפוּתָא", "מָשְׁכוּ", "צִינּוֹרוֹת", "דָּם", "בָּלַדוֹקֵיָא.", "אָמְרִין.", "דִּיהַב", "נַפְשֵׁיהּ", "עַל", "גְּזוּרְתָא."]

inductive Report where | death | pipes | devotion deriving DecidableEq
abbrev narrative := [Report.death,.pipes]
abbrev explanation := [Report.devotion]

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 2).take 4 = ["רִבִּי", "יָסָא", "בַּר", "חַלְפוּתָא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 0).take 6 = ["כַּד", "דְּמָךְ", "רִבִּי", "יָסָא", "בַּר", "חַלְפוּתָא"] ∧
     (words.drop 6).take 4 = ["מָשְׁכוּ", "צִינּוֹרוֹת", "דָּם", "בָּלַדוֹקֵיָא."]) ∧
    (narrative.head? = some .death ∧ narrative.getLast? = some .pipes) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 10).take 5 = ["אָמְרִין.", "דִּיהַב", "נַפְשֵׁיהּ", "עַל", "גְּזוּרְתָא."]) ∧
    (Report.devotion ∈ explanation ∧ Report.devotion ∉ narrative) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LaodiceaAndTheReportedExplanation

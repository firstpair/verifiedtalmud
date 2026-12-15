import VerifiedTalmud.Catalog
/-! 1:7:1. The first flag marks the holiday, the second taking back one’s divorcee. One does not marry, since it is a joy of its own, but may take back a divorcee. The first flag marks Rebbi Jehudah’s view, the second the holiday. He forbids it on the holiday, since it disfigures her at first. -/
namespace Talmud.NoWeddingsOnTheHoliday
open Catalog

def words : List String := ["משנה:", "אֵין", "נוֹשְׂאִין", "נָשִׁים", "בַּמּוֹעֵד", "לֹא", "בְּתוּלוֹת", "וְלֹא", "אַלְמָנוֹת", "וְלֹא", "מְיַיבְּמִין", "מִפְּנֵי", "שֶׁשִּׂמְחָה", "הִיא", "לוֹ.", "אֲבָל", "מַחֲזִיר", "אֶת", "גְּרוּשָׁתוֹ.", "וְעוֹשָׂה", "אִשָּׁה", "תַּכְשִׁיטֶיהָ", "בַּמּוֹעֵד.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "לֹא", "תָּסוּד", "מִפְּנֵי", "שֶׁנִּיוּוּל", "הוּא", "לָהּ:"]

abbrev mayMarry (holiday takeBackDivorcee : Bool) : Bool := !holiday || takeBackDivorcee
abbrev mayUseLime (yehudaView holiday : Bool) : Bool := !(yehudaView && holiday)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 23).take 3 = ["רִבִּי", "יְהוּדָה", "אוֹמֵר"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 1).take 4 = ["אֵין", "נוֹשְׂאִין", "נָשִׁים", "בַּמּוֹעֵד"]) ∧
    (mayMarry true d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 23).take 5 = ["רִבִּי", "יְהוּדָה", "אוֹמֵר", "לֹא", "תָּסוּד"]) ∧
    (mayUseLime true h = !h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.NoWeddingsOnTheHoliday

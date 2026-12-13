import VerifiedTalmud.Catalog
/-! 1:1:10. Rabbi Yehuda ben Pazi’s reported endpoints are certain. On a discrete clock a moment of doubt exists exactly when the sightings are separated by more than one tick. With a two-tick gap every doubtful instant lies one tick after the first star and one before the second. -/
namespace Talmud.PaziTwilightInterval
open Catalog

def words : List String := ["רִבִּי", "יַעֲקֹב", "דְּרוֹמָנָה", "בְשֵׁם", "רִבִּי", "יְהוּדָה", "בֶן", "פָּזִי", "כּוֹכָב", "אֶחָד", "וַדַּאי", "יוֹם.", "שְׁנַיִם", "לַיְלָה.", "וְלֵית", "לֵיהּ", "סָפֵק.", "אִית", "לֵיהּ", "סָפֵק", "בֵּין", "כּוֹכָב", "לְכוֹכָב."]

def uncertain (first second now : Nat) := first < now ∧ now < second

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-pazi» then decide ((words.drop 4).take 4 = ["רִבִּי", "יְהוּדָה", "בֶן", "פָּזִי"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rabbi-yehudah-b-pazi» = true ∧
     (words.drop 8).take 15 = ["כּוֹכָב", "אֶחָד", "וַדַּאי", "יוֹם.", "שְׁנַיִם", "לַיְלָה.", "וְלֵית", "לֵיהּ", "סָפֵק.", "אִית", "לֵיהּ", "סָפֵק", "בֵּין", "כּוֹכָב", "לְכוֹכָב."]) ∧
    ((∃ t, uncertain a b t) ↔ a + 1 < b) := by
  refine ⟨by decide, ?_⟩
  unfold uncertain
  constructor
  · rintro ⟨t,h⟩
    omega
  · intro h
    exact ⟨a+1, by omega, h⟩

theorem consequence (a b t : Nat) :
    (inPassage «rabbi-yehudah-b-pazi» = true ∧
     (words.drop 17).take 6 = ["אִית", "לֵיהּ", "סָפֵק", "בֵּין", "כּוֹכָב", "לְכוֹכָב."]) ∧
    (b = a + 2 → (uncertain a b t ↔ t = a + 1)) := by
  refine ⟨by decide, ?_⟩
  unfold uncertain
  omega

end Talmud.PaziTwilightInterval
